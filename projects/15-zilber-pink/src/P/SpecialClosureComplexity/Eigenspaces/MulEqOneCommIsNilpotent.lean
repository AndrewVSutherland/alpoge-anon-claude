import P.SpecialClosureComplexity.Eigenspaces.IsNilpotentExpEqSum
import P.SpecialClosureComplexity.Eigenspaces.DetNeAlgebraMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.M
open Matrix Filter Topology PureShimura.L PureShimura.E PureShimura.E.IsRegularIsAdicCompleteCondition
variable {r : ℕ} [Fact r.Prime] {D : Dt} {Z : MatrixMvPolynomialCondition D.n ℚ_[r]}

theorem eventuallyGeAtTopAnd {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[r] 𝔸] {G : Submonoid 𝔸} {X Y : 𝔸} (b : Bd G) (h : Tn r G X) (h' : Tn r G Y) :
    Tn r G (X * Y - Y * X) := by
  choose k k1Impl a a1 a2 using fun i : ℕ => ((eventually_ge_atTop i).and (h (1 / (i + 1)) Nat.one_div_pos_of_nat)).exists
  choose g g1 g2 continuousLinearMapInProof using fun i => (b _ (a1 i)).2
  have ta : Tendsto a atTop (𝓝 X) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun i => (a2 i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have tg : Tendsto g atTop (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (g := fun i => ‖(r : ℚ_[r]) ^ k i • a i‖)
    (fun _ => norm_nonneg _) (fun i => by
      rw [← g2 i, add_mul, one_mul, sub_add_cancel_left, norm_neg]; exact finrankEqProd (b _ (g1 i)).1 _)
    (by simpa using (((tendstoGtAtTop_10 (l := r)).comp (tendsto_atTop_mono k1Impl tendsto_id)).smul ta).norm))
  refine Tn.nontrivialTensorProduct.mem_of_tendsto (mul_one (X * Y - Y * X) ▸ ((ta.mul_const Y).sub (ta.const_mul Y)).mul tg) (.of_forall fun i => ?_)
  have := (IsRegularIsAdicCompleteCondition.aevalNeElim r G).smul_mem ((r : ℚ_[r]) ^ k i)⁻¹ ((IsRegularIsAdicCompleteCondition.aevalNeElim r G).sub_mem (h'.conj b (a1 i) (g1 i) (g2 i)) h')
  rwa [show (1 + (r : ℚ_[r]) ^ k i • a i) * Y * g i - Y = (r : ℚ_[r]) ^ k i • ((a i * Y - Y * a i) * g i) by
    rw [← smul_mul_assoc, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    linear_combination (norm := noncomm_ring) Y * g2 i, inv_smul_smul₀ (pow_ne_zero _ analyticAtInProof)] at this
theorem continuousEqAdd_3 (h : IsNilpotent (ad D.L ℚ_[r] Z)) : ∃ a : ℚ_[r] → FlipCondition D.n ℚ_[r], Continuous a ∧ a 0 = ad D.L _ Z ∧
    ∀ t, totalDegreeGt D (t • Z) = 1 + t • a t := by
  obtain ⟨N, e⟩ := h
  refine ⟨fun t => ∑ m ∈ Finset.range (N + 1), t ^ m • ((m + 1).factorial : ℚ)⁻¹ • ad D.L _ Z ^ (m + 1), by fun_prop,
    by simp [Finset.sum_range_succ'], fun t => ?_⟩
  rw [totalDegreeGt, matrixMapSmulEq, IsNilpotent.exp_eq_sum (k := N + 2) (by rw [smul_pow, pow_add _ N, pow_add _ N, e, zero_mul, smul_zero]),
    Finset.sum_range_succ', add_comm, Finset.smul_sum]
  exact congrArg₂ _ (by simp) (Finset.sum_congr rfl fun m _ => by rw [smul_pow, smul_comm, smul_smul t, pow_succ' t])
theorem mulEqOne_128 (h : IsNilpotent (ad D.L ℚ_[r] Z)) : totalDegreeGt D Z * totalDegreeGt D (-Z) = 1 := by rw [totalDegreeGt, totalDegreeGt, matrixMapNegEq]; exact h.exp_mul_exp_neg_self
theorem isNilpotentInProof_2 (h : IsNilpotent (ad D.L ℚ_[r] Z)) (t : ℚ_[r]) : IsNilpotent (ad D.L _ (t • Z)) := matrixMapSmulEq t Z ▸ h.smul t
def mulEqOneCommIsNilpotent (h : IsNilpotent (ad D.L ℚ_[r] Z)) (t : ℚ_[r]) : GL (Fin D.n) ℚ_[r] :=
  ⟨totalDegreeGt D (t • Z), totalDegreeGt D (-(t • Z)), mulEqOne_128 (isNilpotentInProof_2 h t), mul_eq_one_comm.1 (mulEqOne_128 (isNilpotentInProof_2 h t))⟩
theorem continuousEqOne (h : IsNilpotent (ad D.L ℚ_[r] Z)) : Continuous (mulEqOneCommIsNilpotent h) ∧ mulEqOneCommIsNilpotent h 0 = 1 := by
  obtain ⟨a, c, -, e⟩ := continuousEqAdd_3 h
  have : Continuous fun t : ℚ_[r] => totalDegreeGt D (t • Z) := by simp only [e]; fun_prop
  exact ⟨Units.continuous_iff.2 ⟨this, (this.comp continuous_neg).congr fun t => congrArg (totalDegreeGt D) (neg_smul t Z)⟩,
    Units.ext ((e 0).trans (by simp))⟩

theorem idealMembership_2 : CharZeroIsAlgClosedCondition_5 := by
  intro D r _ S N hN genIdentity
  let G : Submonoid (FlipCondition D.n ℚ_[r]) :=
    { carrier := {g | MvPolynomialIsHomogeneousCondition D.L g ∧ (g ∈ S ∧ ‖g‖ ≤ 1) ∧ ∃ g', (g' ∈ S ∧ ‖g'‖ ≤ 1) ∧ g * g' = 1}
      one_mem' := ⟨fun x => by simp, ⟨one_mem _, matrixEqN⟩, 1, ⟨one_mem _, matrixEqN⟩, mul_one 1⟩
      mul_mem' := fun {g k} ⟨a, b, g', c, d⟩ ⟨a', b', k', c', d'⟩ => ⟨a.mul a', ⟨mul_mem b.1 b'.1, (nlImpl b.2 _).trans b'.2⟩, k' * g',
        ⟨mul_mem c'.1 c.1, (nlImpl c'.2 _).trans c.2⟩, by rw [mul_assoc, ← mul_assoc k, d', one_mul, d]⟩ }
  have valuationLePow : Bd G := fun g ⟨a, b, g', c, d⟩ => ⟨b.2, g', ⟨a.fderivIdentity d, c, g, b, mul_eq_one_comm.1 d⟩, d, mul_eq_one_comm.1 d⟩
  have al := genIdentity ((IsRegularIsAdicCompleteCondition.aevalNeElim r G).comap (matrixInProof_14 D.L ℚ_[r])) (fun x a y b => show Tn r G (ad D.L _ (ad D.L _ x *ᵥ y)) from
    mulIdentity_3 x y ▸ eventuallyGeAtTopAnd valuationLePow a b) fun Z m ε e => by
      obtain ⟨n, s⟩ := hN Z m
      obtain ⟨a, c, a0, singleIdentity⟩ := continuousEqAdd_3 n
      have k : ∀ᶠ t : ℚ_[r] in 𝓝 0, totalDegreeGt D (t • Z) ∈ S ∧ ‖totalDegreeGt D (t • Z)‖ ≤ 1 := by
        filter_upwards [((continuous_id.smul c).norm.tendsto 0).eventually_lt_const (u := 1) (by simp)] with t h
        exact ⟨s t, (unfoldInl (by simpa [singleIdentity] using h)).choose_spec.2.1⟩
      filter_upwards [tendstoGtAtTop_10.eventually k, (neg_zero (G := ℚ_[r]) ▸ tendstoGtAtTop_10.neg).eventually k, evalEqZero_8 (l := r) ‖ad D.L ℚ_[r] Z‖ (pow_pos (tendstoGtAtTop (l := r)) 2),
        tendstoGtAtTop_10.eventually (Metric.tendsto_nhds.1 (c.tendsto 0) ε e)] with j k1Impl k2Impl k3 k4
      have hm := expIdentity_29 (L := D.L) (y := (r : ℚ_[r]) ^ j • Z) (by rw [matrixMapSmulEq, norm_smul, norm_pow]; exact k3.le)
      have := normedSpaceEqIsNilpotent (isNilpotentInProof_2 n (r ^ j)) (mul_one 1)
      rw [one_mul, mul_one, one_mul, mul_one] at this
      rw [this] at hm
      rw [neg_smul] at k2Impl
      exact ⟨_, singleIdentity _ ▸ show totalDegreeGt D _ ∈ G from ⟨hm, k1Impl, _, k2Impl, mulEqOne_128 (isNilpotentInProof_2 n _)⟩, by rwa [a0, dist_eq_norm] at k4⟩
  obtain ⟨ε, e0, h⟩ := IsRegularIsAdicCompleteCondition.idealMembership_2 (l := r) valuationLePow {g | MvPolynomialIsHomogeneousCondition D.L g} (fun g m x valuationBound => m.1.mul valuationBound) fun X t a h1 h2 h3 => by
    obtain ⟨y, rfl⟩ := ContinuousOnPiNormIntLeOneTheory.aevalEqPolynomial D.mem X t a h1 h2 h3
    exact al.ge (x := y) trivial
  refine ⟨ε, e0, fun g elimMono d => Metric.mem_closure_iff.2 fun ε' e' => ?_⟩
  obtain ⟨k, m, d'⟩ := h g elimMono.2 ((normIff_3 e0).2 d).le ε' e'
  exact ⟨k, m.2.1.1, by rwa [dist_comm, dist_eq_norm]⟩

theorem isNilpotentInProof_10 {K : Type} [Field K] [CharZero K] {h Z : MatrixMvPolynomialCondition D.n K} {m : ℤ} (m0 : m ≠ 0) (w : Z ∈ submoduleInProof_3 (ad D.L _ h) m) :
    IsNilpotent (ad D.L K Z) := by
  have e := mulIdentity_3 (L := D.L) h Z
  rw [addLeN.1 w, matrixMapSmulEq] at e
  generalize ad D.L _ h = H, ad D.L _ Z = B at e
  by_contra n
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => (j * m : K)) (fun i j e =>
    Nat.cast_injective (mul_right_cancel₀ (Int.cast_ne_zero.2 m0) e)) (fun j => Module.End.hasEigenvalue_of_hasEigenvector
      (x := B ^ j) ⟨Module.End.mem_eigenspace_iff.2 ?_, fun z => n ⟨j, z⟩⟩)
    (Module.End.finite_hasEigenvalue (LinearMap.mulLeft K H - LinearMap.mulRight K H))
  change H * B ^ j - B ^ j * H = _
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show H * B ^ (j + 1) - B ^ (j + 1) * H = (H * B ^ j - B ^ j * H) * B + B ^ j * (H * B - B * H) by rw [pow_succ]; noncomm_ring,
      ih, ← e, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul, Nat.cast_succ, add_one_mul]
theorem wEqTop {h : MatrixMvPolynomialCondition D.n ℚ_[r]} (t : ⨆ k, submoduleInProof_3 (ad D.L _ h) k = ⊤) (w : Z ∈ submoduleInProof_3 (ad D.L _ h) 2)
    (al : ∀ W : Submodule ℚ_[r] (MatrixMvPolynomialCondition D.n ℚ_[r]), Z ∈ W → (∀ b, ∀ w ∈ W, ad D.L _ b *ᵥ w ∈ W) → W = ⊤) (W) (s : Lie.Sub D.L W)
    (n : ∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ submoduleInProof_3 (ad D.L _ h) m}, Y ∈ W) : W = ⊤ := by
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ_[r] (MatrixMvPolynomialCondition D.n ℚ_[r]), ∀ x, x ∈ U ↔ ∀ W, Lie.Sub D.L W ∧
    (∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ submoduleInProof_3 (ad D.L _ h) m}, Y ∈ W) → x ∈ W := ⟨sInf _, fun _ => Submodule.mem_sInf⟩
  have u1 : Lie.Sub D.L U := fun x a y b => (hU _).2 fun W c => c.1 x ((hU x).1 a W c) y ((hU y).1 b W c)
  have primrecGtUnpair : ∀ Y m, m ≠ 0 → Y ∈ submoduleInProof_3 (ad D.L _ h) m → Y ∈ U := fun Y m a b => (hU Y).2 fun W c => c.2 Y ⟨m, a, b⟩
  suffices H : ⊤ ≤ (ContinuousOnPiNormIntLeOneTheory.submoduleInProof_31 (U : Set _) U).comap (matrixInProof_14 D.L ℚ_[r]) from
    eq_top_iff.2 fun x _ => (hU x).1 ((al U (primrecGtUnpair Z 2 two_ne_zero w) fun b => H (x := b) trivial).ge trivial) W ⟨s, n⟩
  refine t.ge.trans (iSup_le fun m b submoduleInProof_8 y my => show ad D.L _ b *ᵥ y ∈ U from ?_)
  obtain rfl | m0 := eq_or_ne m 0
  · refine ((hU y).1 my (U ⊓ U.comap (ad D.L _ b).mulVecLin) ⟨fun x a y c => ⟨u1 x a.1 y c.1, ?_⟩, fun Y ⟨m, a, c⟩ =>
      ⟨primrecGtUnpair Y m a c, primrecGtUnpair _ m a (addLeN.2 ?_)⟩⟩).2
    · show ad D.L _ b *ᵥ ad D.L _ x *ᵥ y ∈ U
      rw [arithmeticEqMvPolynomial]
      exact U.add_mem (u1 _ a.2 y c.1) (u1 x a.1 _ c.2)
    · rw [mulVecLin_apply, arithmeticEqMvPolynomial, addLeN.1 submoduleInProof_8, addLeN.1 c]; simp [valueEqZero, mulVec_smul]
  · exact u1 b (primrecGtUnpair b m m0 submoduleInProof_8) y my

end PureShimura.InvariantKernel.M
