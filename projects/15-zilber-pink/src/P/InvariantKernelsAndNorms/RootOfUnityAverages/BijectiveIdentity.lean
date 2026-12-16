import P.InvariantKernelsAndNorms.FundamentalDomains.SubgroupSubgroupCarrier
import P.InvariantKernelsAndNorms.RootOfUnityAverages.Dense
import P.InvariantKernelsAndNorms.FixedLocusForms.SpanDifferentiableOn
import P.SiegelThetaBounds.ThetaMapImages.BasNatCastMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.M
open Matrix Filter Topology PureShimura.L PureShimura.E PureShimura.E.IsRegularIsAdicCompleteCondition MeasureTheory RealInnerProductSpace
open W (subgroupInProof_4 matrixInProof_6 aevalIff_2 submoduleResidueField SecNilIsNilpotentSecData)
open SiegelModularVarieties.IntegralClosureBounds.hMap_9 (PbImpl)
open H.SubringClassBasTheory (fMembership_5)

theorem normLeMatrix {D : Dt} {r : ℕ} [hr : Fact r.Prime] [gp : Fact IsHomogeneousAevalCondition] (tau : PrimeCoprimeCondition_2) (denseInProof_3 : SubmoduleMeasureCondition) (derivationCondition_2 : DerivationCondition) (sp : W.IsStarProjectionCondition D) (mulLeAck_2 : 16 ≤ r) {Z}
    (T : SpanBoundArithmeticActionCondition D Z) {ν : FlipCondition D.n ℚ_[r] → ℝ → Prop} {b : ℝ} (n1 : ν 1 1) (n2Impl : ∀ g a k b, ν g a → ν k b → ν (g * k) (a * b))
    (toNNRealSubmodule : ∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (totalDegreeGt D (t • Z i j)) b) (hu : ∀ α ∈ subfieldInProof_2 D r 3, matrixInProof_6 α ∈ subgroupInProof_4 D) {y} (hy : y ∈ D.X)
    (h : SubgroupCarrier D) {c c' V R E W : ℕ} (y1Impl : instValuationSubringMax D y y ≤ c') (E2 : 16 * c' * W + 2 ≤ E)
    (op : ∀ g : SubgroupCarrier D, derivLogDeriv D y (g.1 *ᵥ y) ≤ c ^ 2 → submoduleInProof_28 (D.summableGtExp y) R g.1 ∧ submoduleInProof_28 (D.summableGtExp y) R g⁻¹.1)
    (morSubalgebraEndGt : ∀ x, x = y ∨ x = h.1 *ᵥ y → ∀ γ ∈ D.subMembership 3, γ ≠ 1 → 1 ≤ W * derivLogDeriv D x (arithmeticAction γ x)) {p : ℕ → MatrixMvPolynomialCondition D.n ℝ} {m : ℕ → ℕ}
    (v1 : ∀ y ∈ D.X, ∃ γ ∈ D.subMembership 3, ∃ i, 0 < m i ∧ submoduleResidueField D 1 (arithmeticAction γ y) (p i))
    (v2 : ∀ i, p i ∈ D.X ∧ ∀ y, submoduleResidueField D 1 y (p i) → m i ≤ {γ ∈ D.subMembership 3 | submoduleResidueField D c (arithmeticAction γ y) (p i)}.encard)
    (v3 : ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ V) {j : ℕ}
    (hj : 2 * ((2 * ((2 * D.n ^ 4 * R * E + 1) * R) + 1) ^ D.n) ^ D.n * V < 2 ^ j) :
    ∃ α ∈ subfieldInProof_2 D r 3, ∃ g, ν g ((b ^ 4) ^ (j + 1)) ∧ ‖idealEqFinrank ℚ_[r] α‖ ≤ ‖g‖ + 1 ∧
      ∀ v, instValuationSubringMax D (h.1 *ᵥ y) ((matrixInProof_6 α - h.1) *ᵥ v) ≤ (4 / E) ^ 2 * instValuationSubringMax D y v := by
  letI : MeasurableSpace (SubgroupCarrier D) := borel _
  haveI : BorelSpace (SubgroupCarrier D) := ⟨rfl⟩
  obtain ⟨N, hN⟩ := existsMatrix_10 (yMemPts hy).2
  have E3 : (16 * c' * W + 2 : ℝ) ≤ E := by exact_mod_cast E2
  have E1Impl : (2 : ℝ) ≤ E := le_trans (by simp; positivity) E3
  have subalgebraInProof_4 : (0 : ℝ) < E := by linarith
  have nn : ∀ v, 0 ≤ instValuationSubringMax D y v := fun v => (yMemPts hy).2.posSemidef.dotProduct_mulVec_nonneg v
  have om : ∀ (A) (a : ℝ) v, N A ≤ a → instValuationSubringMax D y (A *ᵥ v) ≤ a ^ 2 * instValuationSubringMax D y v := fun A a v l =>
    (hN.op A v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hN.nn A) l 2) (nn v))
  obtain ⟨κ, hκ⟩ : ∃ κ : SubgroupCarrier D → ℝ, ∀ g, κ g = max 0 (1 - E * N (g.1 - 1)) := ⟨_, fun _ => rfl⟩
  have k1Impl : Continuous κ := funext hκ ▸ continuous_const.max (continuous_const.sub (continuous_const.mul
    (hN.addBound_2.comp (continuous_subtype_val.sub continuous_const))))
  have k2Impl : ∀ g, κ g ≠ 0 → N (g.1 - 1) < 1 / E := fun g n => (lt_div_iff₀' subalgebraInProof_4).2 (by_contra fun l =>
    n ((hκ g).trans (max_eq_left (by linarith))))
  have k3 : ∀ g, 0 ≤ κ g ∧ κ g ≤ 1 := fun g => hκ g ▸ ⟨le_max_left _ _, max_le zero_le_one (by nlinarith [hN.nn (g.1 - 1)])⟩
  have mvPolynomialInProof : κ 1 ≠ 0 := by rw [hκ, show (1 : SubgroupCarrier D).1 - 1 = 0 from sub_self _, hN.z]; simp
  have k4 : HasCompactSupport κ := .intro ((gp.out D).1.isClosedEmbedding_subtypeVal.isCompact_preimage
    (((gp.out D).2.2.2.2 y hy).1 ((1 / E) ^ 2 * instValuationSubringMax D y y))) fun g n => by_contra fun z => n ⟨g.2, by
      simpa only [sub_mulVec, one_mulVec, derivLogDeriv] using om _ _ y (k2Impl g z).le⟩
  have k5 : ∀ (g w x : SubgroupCarrier D) v, κ x ≠ 0 → κ (g⁻¹ * w * x) ≠ 0 → instValuationSubringMax D (g.1 *ᵥ y) ((w.1 - g.1) *ᵥ v) ≤ (4 / E) ^ 2 * instValuationSubringMax D y v :=
    fun g w x v a b => by
    rw [show w.1 - g.1 = g.1 * ((g⁻¹ * w).1 - 1) by
      rw [mul_sub, mul_one]; exact congrArg (·.1 - g.1) (mul_inv_cancel_left g w).symm, ← mulVec_mulVec, arithmeticActionIdentity_68, div_eq_mul_one_div]
    exact om _ _ v (hN.isOpenMemTarget (one_div_le_one_div_of_le two_pos E1Impl) (k2Impl x a) (k2Impl _ b))
  have fr : ∀ g : SubgroupCarrier D, g = 1 ∨ g = h → ∀ γ ∈ subgroupSubgroupCarrier_2 D 3, ∀ x, κ x ≠ 0 → κ (g⁻¹ * γ * g * x) ≠ 0 → γ = 1 := by
    rintro g e w ⟨γ, m, hw⟩ x a b
    by_contra n
    have l := morSubalgebraEndGt (g.1 *ᵥ y) (by rcases e with rfl | rfl; exacts [.inl (one_mulVec y), .inr rfl]) γ m fun e =>
      n (Subtype.ext (hw.trans ((congrArg (idealIdentity ℝ) e).trans idealIdentityEqOne)))
    rw [mul_assoc g⁻¹] at b
    have u := k5 g (w * g) x y a b
    rw [sub_mulVec, show (w * g).1 *ᵥ y = arithmeticAction γ (g.1 *ᵥ y) from (mulVec_mulVec y w.1 g.1).symm.trans (congrArg (· *ᵥ g.1 *ᵥ y) hw)] at u
    replace l := l.trans (mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left y1Impl (sq_nonneg _))) (Nat.cast_nonneg W))
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ (by positivity)] at l
    nlinarith
  have : DiscreteTopology (subgroupSubgroupCarrier_2 D 3) := discreteTopology_of_isOpen_singleton_one (by
    rw [show ({1} : Set (subgroupSubgroupCarrier_2 D 3)) = {γ | κ γ.1 ≠ 0} from Set.ext fun γ => ⟨fun e : γ = 1 => e ▸ mvPolynomialInProof, fun e =>
      Subtype.ext (fr 1 (.inl rfl) γ γ.2 1 mvPolynomialInProof (by simpa using e))⟩]
    exact isOpen_ne_fun (k1Impl.comp continuous_subtype_val) continuous_const)
  obtain ⟨F, fd, zMod_25⟩ := isFundamentalDomainLePow Measure.haar hu hy v1 v2 v3
  replace zMod_25 := zMod_25.trans (mul_le_mul_left (framePre Measure.haar hN (U := {g | 1 / 2 ≤ κ g}) (M := 2 * D.n ^ 4 * R * E + 1) (Nat.succ_pos _) op
    fun g l => (hκ g).ge.trans' (le_max_of_le_right (by
      rw [← div_eq_mul_inv, mul_div_assoc', le_div_iff₀ (by positivity)] at l
      push_cast at l
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * D.n ^ 4 * R * E + 1 by positivity)
      nlinarith [mul_le_mul_of_nonneg_left l subalgebraInProof_4.le]))) _)
  generalize ((2 * ((2 * D.n ^ 4 * R * E + 1) * R) + 1) ^ D.n) ^ D.n = K at hj zMod_25
  have fin : K * Measure.haar {g | 1 / 2 ≤ κ g} * V ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ((measure_mono fun g (a : _ ≤ _) =>
    subset_tsupport κ (one_half_pos.trans_le a).ne').trans_lt k4.isCompact.measure_lt_top).ne) (by simp)
  obtain ⟨Q, k, e, q1Impl, q2Impl, q3Impl, q4Impl⟩ := rep _ Measure.haar (subgroupSubgroupCarrier_2 D 3) (subgroupSubgroupCarrier D r) (fun j => subgroupSubgroupCarrier_2 D (3 * r ^ j)) F κ (subringInProof_39 dvd_rfl) rfl
    (fun i j l g m => m.imp fun γ => And.imp_left fun a => subMembershipLePow (mul_dvd_mul_left 3 (pow_dvd_pow r l)) a) (relIndexNePow (by omega) hu) fd
    (zMod_25.trans_lt fin.lt_top) k1Impl k4 k3
  have := logLeFinrank (subgroupSubgroupCarrier_2 D 3)
  have subfieldInProof_4 : 0 < Measure.haar.real F := ENNReal.toReal_pos (fd.measure_ne_zero (NeZero.ne _)) (zMod_25.trans_lt fin.lt_top).ne
  have s1 : 1 ≤ 2 * K * V * ⟪k 1, e⟫ := le_of_mul_le_mul_right (by
    have a := ENNReal.toReal_mono fin zMod_25
    have b := mul_meas_ge_le_integral_of_nonneg (μ := Measure.haar) (.of_forall fun g => (k3 g).1)
      (k1Impl.integrable_of_hasCompactSupport k4) (1 / 2)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at a
    rw [mul_assoc, (q4Impl 1).2.1]
    nlinarith [mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ K * V by positivity)]) subfieldInProof_4
  obtain ⟨a, a1, a2, a3⟩ := matrixIffSubMembership hu
  obtain ⟨δ, g, d1, d2⟩ := normLeBoundedContinuousFunction tau denseInProof_3 derivationCondition_2 sp mulLeAck_2 T n1 n2Impl toNNRealSubmodule a a2 Q (by simpa only [a3] using q1Impl) q2Impl q3Impl (u := k 1) (v := k h) (j := j)
    (fun w j f d => ((q4Impl 1).2.2.2 h).2 w j (by simpa only [a3] using f) (Subtype.dense_iff.2 (d.trans (closure_mono (by
      rintro _ ⟨_, ⟨δ, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨δ, m, rfl⟩, (a1 δ).symm⟩))))) (by
      have b1Impl := (q4Impl 1).2.2.1 (fr 1 (.inl rfl))
      have b2Impl := (q4Impl h).2.2.1 (fr h (.inr rfl))
      rw [mul_right_cancel₀ subfieldInProof_4.ne' ((q4Impl h).2.1.trans (q4Impl 1).2.1.symm)] at b2Impl
      have b3Impl : (2 * K * V : ℝ) < 2 ^ j := by exact_mod_cast hj
      have b4Impl : 0 < ⟪k 1, e⟫ := pos_of_mul_pos_right (one_pos.trans_le s1) (by positivity)
      nlinarith [sq_nonneg (‖k 1‖ - ‖k h‖), mul_lt_mul_of_pos_right b3Impl (mul_pos b4Impl b4Impl), mul_le_mul_of_nonneg_right s1 b4Impl.le])
  obtain ⟨γ, m, γ', m', x, x1, x2Impl⟩ := ((q4Impl 1).2.2.2 h).1 δ d1
  have z : ∀ ε : subgroupSubgroupCarrier D r, ε.1 ∈ subgroupSubgroupCarrier_2 D 3 → ‖idealEqFinrank ℚ_[r] (a ε)‖ ≤ 1 := fun ε m => ((a3 3 ε).1 m).elim fun γ e => by
    rw [← e.2, show idealEqFinrank ℚ_[r] (isAlgebraicIff γ) = adjoinEqA ℚ_[r] γ.1 from flipConditionEq _]; exact nz _
  obtain ⟨ε, rfl⟩ : ∃ ε : subgroupSubgroupCarrier D r, ε.1 = γ := ⟨⟨γ, subringInProof_39 dvd_rfl m⟩, rfl⟩
  obtain ⟨ε', rfl⟩ : ∃ ε : subgroupSubgroupCarrier D r, ε.1 = γ' := ⟨⟨γ', subringInProof_39 dvd_rfl m'⟩, rfl⟩
  refine ⟨a (ε' * δ * ε), (a2 _).2 ⟨_, rfl⟩, g, d2.1, ?_, fun v => ?_⟩
  · rw [map_mul, map_mul, map_mul, map_mul]
    exact (finrankEqProd (z ε m) _).trans ((nlImpl (z ε' m') _).trans ((norm_le_insert' _ g).trans (add_le_add_right d2.2.le _)))
  rw [show matrixInProof_6 (a (ε' * δ * ε)) = _ from a1 _]
  exact k5 h _ x v x1 (by rwa [mul_one] at x2Impl)

theorem bijectiveIdentity (kroneckerMapEqTrace : ModelClosedConditionCondition) (gp : IsHomogeneousAevalCondition) (num : PrimrecPrimrecRelCondition_2) (fromBlocksEqZero : MemPtsSubMembershipCondition) (withLpEqStar : FixedLocusForms.SubsemiringDepCoprimeCondition) (tr : FlipClosedCondition) (isHomogeneousIdentity : SubmoduleMatrixAlgebraicCondition_2) (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (denseInProof_3 : SubmoduleMeasureCondition)
    (derivationCondition_2 : DerivationCondition) (integralIdentity : ValuationSubringContainsSpecial) : SubmoduleMatrixAlgebraicCondition := by
  intro D₀ y₀ t₀ cut n
  obtain ⟨s₀, -, fullEqSingle, y0Impl⟩ := cut.existsMvPolynomialIdeal
  obtain ⟨r, hr, mulLeAck_2, Z₀, T₀⟩ := existsPrime fullEqSingle
  obtain ⟨c3Impl, toAffinePoint⟩ := toAffineIdentity T₀
  obtain ⟨d, polynomialMvPolynomial⟩ := maximalIdealIdentity num tr isHomogeneousIdentity s₀ y0Impl n
  obtain ⟨c1, -, num⟩ := num n
  obtain ⟨c2, fromBlocksEqZero⟩ := fromBlocksEqZero n
  obtain ⟨ofNatCond, integralIdentity⟩ := integralIdentity n
  have := Fact.mk gp
  have k := SiegelModularVarieties.IntegralClosureBounds.hMap_9.PbImpl.const
  have i := SiegelModularVarieties.IntegralClosureBounds.hMap_9.PbImpl.idImpl
  have pE := (((k (16 * c1)).mul (fMembership_5 c2 (i.add ((k 2).mul (fMembership_5 2 ((k d).mul i)))))).add (k 2)).add ((k 16).mul i)
  obtain ⟨c, hc⟩ := (((fMembership_5 (c3Impl * 4) ((k 4).mul (((k 2).mul (fMembership_5 n (fMembership_5 n (((k 2).mul ((((k (2 * n ^ 4 * (1 + ofNatCond) ^ c1)).mul pE).add
    (k 1)).mul (k ((1 + ofNatCond) ^ c1)))).add (k 1))))).mul (fMembership_5 ofNatCond i)))).mul (fMembership_5 c3Impl i)).add (k 1)).mul (k r)
  refine ⟨c, (), trivial, fun D ι X t sp le b _ Z h hh idealInProof_2 => ?_⟩
  obtain ⟨Z', ν, T, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := toAffinePoint D ι X b
  replace polynomialMvPolynomial := polynomialMvPolynomial D ι X sp le b
  replace fromBlocksEqZero := fromBlocksEqZero D X le sp b.2.2.2.2.1 3
  obtain ⟨p, m, v1, v2, v3⟩ := integralIdentity D X le sp b.2.2.2.2.1
  have hu := fun α => matrixMemSubgroup_2 (r := r) (α := α) (by omega) fun α q => withLpEqStar D α q sp
  replace hc := hc (X + Z + 2) (by omega)
  generalize aevalIff_2 ι y₀ = y at polynomialMvPolynomial idealInProof_2 ⊢
  have hy := polynomialMvPolynomial.1
  have nn : ∀ v, 0 ≤ instValuationSubringMax D y v := fun v => (yMemPts hy).2.posSemidef.dotProduct_mulVec_nonneg v
  dsimp only at hc
  generalize hW : (X + Z + 2 + 2 * (d * (X + Z + 2)) ^ 2) ^ c2 = W at hc
  generalize hE : 16 * c1 * W + 2 + 16 * (X + Z + 2) = E at hc
  generalize hY : 2 * ((2 * ((2 * n ^ 4 * (1 + ofNatCond) ^ c1 * E + 1) * (1 + ofNatCond) ^ c1) + 1) ^ n) ^ n * (X + Z + 2) ^ ofNatCond = Y at hc
  have op : ∀ x ∈ D.X, ∀ x' ∈ D.X, derivLogDeriv D x' x ≤ ofNatCond ^ 2 → ∀ v, 0 ≤ instValuationSubringMax D x' v → instValuationSubringMax D x v ≤ ((1 + ofNatCond) ^ c1 : ℕ) ^ 2 * instValuationSubringMax D x' v :=
    fun x a x' b l v p => ((num D le x a x' b).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (le_trans (by
      have := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg ofNatCond, l⟩
      push_cast; gcongr) (le_self_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) two_ne_zero)) p)
  have morSubalgebraEndGt : ∀ (Z' : ℕ) x, SecNilIsNilpotentSecData D Z' x → X + Z' + 2 ≤ X + Z + 2 + 2 * (d * (X + Z + 2)) ^ 2 → ∀ γ ∈ D.subMembership 3, γ ≠ 1 →
      1 ≤ W * derivLogDeriv D x (arithmeticAction γ x) := fun Z' x a l γ m n => (((fromBlocksEqZero Z' x a).2 γ m n dvd_rfl).1).trans (mul_le_mul_of_nonneg_right
    (by rw [← hW]; exact_mod_cast Nat.pow_le_pow_left l c2) ((yMemPts a.1).2.posSemidef.dotProduct_mulVec_nonneg _))
  obtain ⟨α, a1, g, a2, a3, a4Impl⟩ := normLeMatrix (inlSubgroup fractionRingAlgebraMap l2Impl) denseInProof_3 derivationCondition_2 sp mulLeAck_2 T n1 n2Impl toNNRealSubmodule hu hy ⟨h, hh⟩ (c := ofNatCond) (V := (X + Z + 2) ^ ofNatCond)
    (R := (1 + ofNatCond) ^ c1) (E := E) (W := W) (num D le y hy y hy).2.2.2.2.2.2.1 (by omega) (fun g l => by
      have gy := (subgroupEquiv_2 g).2 y hy
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have := op y hy _ gy (((kroneckerMapEqTrace D y hy).2.2.1 _ gy).2.2.1 ▸ l) (g.1 *ᵥ v)
        rw [arithmeticActionIdentity_68] at this
        exact this (nn v)
      exact (MonodromyBounds.PbImpl.arithmeticActionIdentity_25 (subgroupEquiv_2 g).1 y v).ge.trans (op _ gy y hy l v (nn v)))
    (fun x e => e.elim (fun e => e ▸ morSubalgebraEndGt _ y polynomialMvPolynomial (by
      have : 2 * (d * X) ^ 2 ≤ 2 * (d * (X + Z + 2)) ^ 2 := by gcongr; omega
      omega)) fun e => e ▸ morSubalgebraEndGt Z _ idealInProof_2 (by omega)) v1 v2 (fun s => (v3 s).trans (by push_cast; gcongr; simp))
    (j := Nat.log 2 Y + 1) (lt_of_le_of_lt (by
      rw [← hY]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow (pow_le_pow (by gcongr) (by omega) le)
        (Nat.one_le_pow _ _ (by omega)) le))) (Nat.lt_pow_succ_log_self one_lt_two Y))
  refine ⟨α, ⟨subsemiringDep_8 a1, hu α a1, (posLogInProof a1 (Nat.succ_ne_zero _) (a3.trans ?_)).imp fun q h => ⟨h.1, h.2.1.trans hc, h.2.2⟩⟩, fun v => ?_⟩
  · have : ((2 ^ c3Impl) ^ 4) ^ (Nat.log 2 Y + 1 + 1) * (X + 2) ^ c3Impl ≤ (4 * Y) ^ (c3Impl * 4) * (X + Z + 2) ^ c3Impl := by
      have := Nat.pow_log_le_self 2 (show Y ≠ 0 by rw [← hY]; positivity)
      rw [← pow_mul 2, pow_right_comm]
      gcongr <;> omega
    rw [Nat.cast_succ]
    exact add_le_add_left ((powBoundInProof_3 g _ a2).trans (by exact_mod_cast this)) 1
  have E1Impl : (16 * Z + 1 : ℝ) ≤ E := by exact_mod_cast (by omega : 16 * Z + 1 ≤ E)
  have SubalgebraAddBoundMatrixIdentityData : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  refine (mul_le_mul_of_nonneg_left (a4Impl v) SubalgebraAddBoundMatrixIdentityData).trans (mul_assoc _ _ (instValuationSubringMax D y v) ▸ mul_le_of_le_one_left (nn v) ?_)
  rw [div_pow, mul_div_assoc', div_le_one (pow_pos (by linarith) 2)]
  nlinarith

end PureShimura.InvariantKernel.M
