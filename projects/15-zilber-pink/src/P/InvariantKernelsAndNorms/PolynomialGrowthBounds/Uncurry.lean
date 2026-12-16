import P.InvariantKernelsAndNorms.WeightFiltrations.UncurryCastEqZero
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.Delta
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix PureShimura.L
open W (matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut submoduleResidueField submoduleAddSubmonoid IsStarProjectionCondition)
open N.A (matrixInProof_56 AddSubgroupIsOpenDifferentiableOn dualNumber Dual submoduleInProof_29 TotalDegreeCondition grImpl bBound submoduleLeP antitoneSubmodule submoduleMembership_8 matrixIdentity_39)
open N.endInProof (mvPolynomialIff matrixGtEval inlInProof DifferentiableAtMatrixCondition idealIdentity_4 detNeSingle)
open scoped N.endInProof
variable {n : ℕ} {D : Dt} {x u : MatrixMvPolynomialCondition D.n ℝ} {P : memPts D.n} {T : ℝ}
theorem matrixSubring_35 (z : MatrixSubringCondition) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 9) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (D : Dt) x P (T : ℝ) (ι : Type) (A : ι → MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℝ), D.n ≤ n → MatrixEncardCondition D x P T →
    (∀ a i, A a (elimInProof_5 P i) ∈ laurentSeries D.n ∧ 𝐐[D, x] (A a (elimInProof_5 P i)) (A a (elimInProof_5 P i)) ≤ T) → ∃ v, mvPolynomialInProof_23 D x (T ^ c) A v := by
  choose c hRelativeInequalityAtIdentity z using fun m => (z m).ex
  obtain ⟨c', hc⟩ := PureShimuraBounds.SizeBounds.isBoundedAtImInftyGtModularForm c n
  refine ⟨n + n + (3 * c' + 3 * c' + 1), fun D x P T ι A l s h => ?_⟩
  have t := s.2.1
  have C := addBound_2 s.1
  have b : (⌈T⌉₊ + 2 : ℝ) ^ c D.n ≤ T ^ (3 * c') := (pow_le_pow_left₀ (by positivity) (show _ ≤ T ^ 3 by
    nlinarith [Nat.ceil_lt_add_one (show 0 ≤ T by linarith), pow_le_pow_left₀ zero_le_two t 2]) _).trans
      ((pow_mul T 3 _).ge.trans (idealBound t (Nat.mul_le_mul_left _ (hc ⟨_, l, rfl⟩))))
  choose r hr using fun a i j => mIdentity (elimMemLaurentSeries (P := P) i) (h a j).1
  choose K hK using fun i j => mIdentity (elimMemLaurentSeries (P := P) i) (elimMemLaurentSeries (P := P) j)
  have mvPolynomialInProof : ∀ c, (∀ q ∈ Set.range (Function.uncurry r), cardIdentity_2 q ⬝ᵥ c = 0) ↔ ∀ a, A a (idealIdentity ℝ P *ᵥ c) = 0 := fun c => by
    rw [Set.forall_mem_range, Prod.forall]
    refine forall_congr' fun a => ?_
    simp only [Function.uncurry_apply_pair, fun i => row (F := mvPolynomialIff D (elimInProof_5 P i) ∘ₗ A a) (hr a i) c, LinearMap.comp_apply]
    exact ⟨fun k => C.mulEqZero (LinearMap.congr_fun ((elimInProof_5 P).ext (f₁ := (mvPolynomialIff D).flip _) (f₂ := 0) k)), fun k i => by rw [k, map_zero]⟩
  have k1Impl : ∀ c, (∀ q ∈ Set.range (Function.uncurry r), q ⬝ᵥ c = 0) ↔ ∀ a, A a (idealIdentity ℝ P *ᵥ cardIdentity_2 c) = 0 := fun c => by
    simp only [← mvPolynomialInProof, ← cardIdentityIdentity_8, Int.cast_eq_zero]
  have k2Impl : ∀ a b, a ⬝ᵥ of K *ᵥ b = 0 ↔ mvPolynomialIff D (idealIdentity ℝ P *ᵥ cardIdentity_2 a) (idealIdentity ℝ P *ᵥ cardIdentity_2 b) = 0 := fun a b => by
    rw [← Int.cast_eq_zero (α := ℝ), dotProduct_comm, cardIdentityIdentity_8, row (P := P) (r := of K *ᵥ b) (F := (mvPolynomialIff D).flip (idealIdentity ℝ P *ᵥ cardIdentity_2 b)) fun i =>
      (row (hK i) _).symm.trans (cardIdentityIdentity_8 _ _).symm, LinearMap.flip_apply]
  have e : ∀ u, idealIdentity ℝ P *ᵥ idealIdentity ℝ P⁻¹ *ᵥ u = u := fun u => by rw [mulVec_mulVec, (idealIdentityIdentity P).1, one_mulVec]
  have e' : ∀ u, idealIdentity ℝ P⁻¹ *ᵥ idealIdentity ℝ P *ᵥ u = u := fun u => by rw [mulVec_mulVec, (idealIdentityIdentity P).2, one_mulVec]
  obtain ⟨v, v1, v2, v3⟩ := z D.n ⌈T⌉₊ (Set.range (Function.uncurry r)) (Set.forall_mem_range.2 fun p j =>
    s.cardFactorial (h p.1 j).2 p.2 (hr p.1 p.2 j))
  have sp : ∀ u, (∀ a, A a u = 0) → u ∈ Submodule.span ℝ (Set.range fun j => idealIdentity ℝ P *ᵥ cardIdentity_2 (v j)) := fun u k => by
    obtain ⟨t, q⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (v2 (idealIdentity ℝ P⁻¹ *ᵥ u) ((mvPolynomialInProof _).2 (by rwa [e])))
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨t, by simpa only [e, mulVec_sum, mulVec_smul] using congrArg (idealIdentity ℝ P *ᵥ ·) q⟩
  have or : ∀ w, (∀ j, w ⬝ᵥ of K *ᵥ v j = 0) → ∀ u, (∀ a, A a u = 0) → mvPolynomialIff D (idealIdentity ℝ P *ᵥ cardIdentity_2 w) u = 0 := fun w q u k =>
    (Submodule.span_le (p := LinearMap.ker (mvPolynomialIff D _))).2 (Set.range_subset_iff.2 fun j => (k2Impl _ _).1 (q j)) (sp u k)
  refine ⟨_, fun j => ⟨laurentSeriesMembership_3 _ (cardIdentityMemLaurentSeries _), (diagonalLePow s.1 (P := P) fun i => forallFinTwoSignIdentityMap t ?_ (s.ackMembership i) (C.valueNonneg_12 _)).trans
    (forallFinTwoSignIdentityMap t (powBoundInProof_67 t (Nat.cast_nonneg _) (powBoundInProof_40 l t)) le_rfl (by positivity)), (k1Impl _).1 (v1 j).2⟩, sp, fun nd => ?_⟩
  · rw [elimEqIdealIdentity, e', cardIdentityIdentity_2, ← sq_abs]
    exact powBoundInProof_67 t (abs_nonneg _) (le_trans (by exact_mod_cast (v1 j).1 i) b)
  obtain ⟨N, n0, n1, q⟩ := v3 (of K) (fun i j => s.cardFactorial (s.2.2 j) i (hK i j)) (Matrix.ext fun i j => Int.cast_injective (α := ℝ)
    ((hK j i).symm.trans ((C.symm _ _).trans (hK i j)))) fun w a o => injectiveCardIdentity (by
      rw [← e' (cardIdentity_2 w), nd _ ((k1Impl w).1 a) (or w o _ ((k1Impl w).1 a)), mulVec_zero]
      exact (map_zero (mkCardIdentity _)).symm)
  refine ⟨N, n0, le_trans (by exact_mod_cast n1) (b.trans (idealBound t (by omega))), fun a => ?_⟩
  obtain ⟨b, b1Impl, b2Impl⟩ := q (P⁻¹.1 *ᵥ a)
  refine ⟨P.1 *ᵥ b, by simpa only [cardIdentityCast] using (k1Impl b).1 b1Impl, fun u k => ?_⟩
  have := or _ b2Impl u k
  rwa [show cardIdentity_2 (N • P⁻¹.1 *ᵥ a - b) = (N : ℝ) • cardIdentity_2 (P⁻¹.1 *ᵥ a) - cardIdentity_2 b from funext fun i => by simp, mulVec_sub, mulVec_smul,
    cardIdentityCast, e, ← cardIdentityCast] at this
theorem matrixSubring_6 (z : MatrixSubringCondition) (n j : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 j)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 10) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (D : Dt) x P (T : ℝ) (ι : Type) (A : ι → MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℝ), D.n ≤ n → MatrixEncardCondition D x P T →
    (∀ a i, A a (elimInProof_5 P i) ∈ laurentSeries D.n ∧ 𝐐[D, x] (A a (elimInProof_5 P i)) (A a (elimInProof_5 P i)) ≤ T ^ (j + 1)) → ∃ v, mvPolynomialInProof_23 D x (T ^ c) A v :=
  let (.intro (b := _) c h) := matrixSubring_35 z n
  ⟨(j + 1) * c, fun D x P T ι A l s k => pow_mul T _ c ▸ h D x P _ ι A l
    (s.mono (le_self_pow₀ (by linarith [s.2.1]) j.succ_ne_zero)) k⟩
theorem matrixSubringConstantZero (w : MvPolynomialTopCondition_8) (z : MatrixSubringCondition) (Z : MvPolynomialTopCondition_80) : MvPolynomialTopCondition_28 := fun n => by
  obtain ⟨c, w⟩ := mvPolynomialTop_6 w n
  obtain ⟨ζ, -, Z⟩ := Z n
  obtain ⟨c1, z1Impl⟩ := matrixSubring_6 z n 4
  obtain ⟨c2, z2Impl⟩ := matrixSubring_6 z n (2 + (ζ + (n + n + c1)) + (2 + (ζ + (n + n + c1))) + n + 1 + 1)
  obtain ⟨c3Impl, powMemAddSubmonoid⟩ := matrixSubring_6 z n c2
  refine ⟨c * (n + 4 + c3Impl), fun D X l s d B α x constantZeroImpl h k => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  obtain ⟨P, S⟩ := w B x k
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have b1Impl : (1 : ℝ) ≤ B := Nat.one_le_cast.2 constantZeroImpl
  have tb : (B : ℝ) ≤ ((X + B + 2) ^ c) ^ 1 := by
    linarith [pow_one ((X + B + 2 : ℝ) ^ c), le_self_pow₀ (show (1 : ℝ) ≤ X + B + 2 by linarith) c0.ne']
  have fin : ((X + B + 2 : ℝ) ^ c) ^ (n + 4 + c3Impl) = ((X + B + 2) ^ (c * (n + 4 + c3Impl)) : ℕ) := by rw [← pow_mul]; norm_cast
  generalize (X + B + 2 : ℝ) ^ c = T at S tb fin
  have t := S.2.1
  have C := addBound_2 S.1
  choose q q0 q1Impl totalDegreeIffEval using fun i => (h i).2.1
  have r := fun i => subringMatrix_3 (h i).1
  have e : ∀ i, matrixInProof_6 (α i) *ᵥ x = x := fun i => (h i).2.2
  have fx : ∀ i u, ((q i : ℝ) • ((matrixInProof_6 (α i)).mulVecLin - LinearMap.id) : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℝ) u = 0 ↔ matrixInProof_6 (α i) *ᵥ u = u := fun i u => by
    show (q i : ℝ) • (matrixInProof_6 (α i) *ᵥ u - u) = 0 ↔ _
    rw [smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (q0 i).ne'), sub_eq_zero]
  obtain ⟨v, v1, v2, -⟩ := z1Impl D x P T _ (fun i => (q i : ℝ) • ((matrixInProof_6 (α i)).mulVecLin - LinearMap.id)) l S fun i j => by
    show (q i : ℝ) • (matrixInProof_6 (α i) *ᵥ elimInProof_5 P j - elimInProof_5 P j) ∈ _ ∧ 𝐐[D, x] ((q i : ℝ) • (matrixInProof_6 (α i) *ᵥ elimInProof_5 P j - elimInProof_5 P j)) ((q i : ℝ) • _) ≤ _
    have := idealIdentityMulVecMulVecEq (r i).1 x (elimInProof_5 P j) (elimInProof_5 P j)
    have a := linearMapAddApply t (S.ackMembership j) (S.ackMembership j)
    rw [e] at this
    exact ⟨smul_sub (q i : ℝ) _ (elimInProof_5 P j) ▸ sub_mem (matrixMemLaurentSeries (totalDegreeIffEval i) (elimMemLaurentSeries j)) (laurentSeriesMembership_2 ⟨q i, rfl⟩ (elimMemLaurentSeries j)), (matrixIdentity_39 _ _).trans_le
      ((forallFinTwoSignIdentityMap t (powBoundInProof_67 t (q i).cast_nonneg ((Nat.cast_le.2 (q1Impl i)).trans tb)) ((C.matrixGt_4 _ _).trans
        (by linarith [linearMapAddApply t a a] : _ ≤ T ^ (1 + 1 + 1))) (C.valueNonneg_12 _)).trans (idealBound t (by omega)))⟩
  simp only [fx] at v1 v2
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 + (ζ + (n + n + c1)) := ⟨_, rfl⟩
  rw [← hρ] at z2Impl
  obtain ⟨μ, a1⟩ := addNotMemInsert S.1 (fun j => (v1 j).2.1) (Submodule.smul_mem _ (T ^ ρ) (v2 x e))
  have w1Impl : ∑ j, (μ j : ℝ) • v j ∈ laurentSeries D.n := sum_mem fun j _ => laurentSeriesMembership_2 ⟨_, rfl⟩ (v1 j).1
  have w2Impl : ∀ i, matrixInProof_6 (α i) *ᵥ ∑ j, (μ j : ℝ) • v j = ∑ j, (μ j : ℝ) • v j := fun i => by
    simp only [mulVec_sum, mulVec_smul, fun j => (v1 j).2.2 i]
  generalize ∑ j, (μ j : ℝ) • v j = u at a1 w1Impl w2Impl
  have p : 0 < T ^ ρ := pow_pos (by linarith) _
  have matrixLog := (negMulNegMulAssocLe (yMemPts S.1)).trans (powBoundInProof_40 l t)
  rw [Fintype.card_fin] at a1
  replace a1 := a1.trans (forallFinTwoSignIdentityMap t (powBoundInProof_67 t (Nat.cast_nonneg _) (powBoundInProof_40 l t)) le_rfl (by positivity))
  have a2 : ζ * derivLogDeriv D x ((T ^ ρ)⁻¹ • u) ≤ (1 / B) ^ 2 := by
    rw [derivLogDeriv, matrixIdentity_37, show (T ^ ρ)⁻¹ • u - x = (T ^ ρ)⁻¹ • (u - T ^ ρ • x) by rw [smul_sub, inv_smul_smul₀ p.ne'], matrixIdentity_39, one_div,
      inv_pow, inv_pow, mul_left_comm, inv_mul_le_iff₀ (pow_pos p 2), le_mul_inv_iff₀ (by positivity), mul_comm, ← pow_mul]
    exact (forallFinTwoSignIdentityMap t (powBoundInProof_67 t B.cast_nonneg tb) (forallFinTwoSignIdentityMap t (powBoundInProof_40 le_rfl t) a1 (C.valueNonneg_12 _)) (mul_nonneg ζ.cast_nonneg (C.valueNonneg_12 _))).trans
      (idealBound t (by omega))
  have a3 : (1 / B : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 b1Impl)
  obtain ⟨x', m, d1, d2, d3⟩ := Z D l x S.1 _ (a2.trans a3)
  simp only [matrixMapSmulEq, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero p.ne')] at d2 d3
  replace d1 := d1.trans a2
  have e0 : ⁅u, x'⁆ = 0 := (d2 x' m).2 rfl
  have a4Impl : 𝐐[D, x] u u ≤ T ^ (ρ + ρ + n + 1 + 1) := by
    have := C.addIdentity_46 (u - T ^ ρ • x) (T ^ ρ • x)
    have a := linearMapAddApply t (a1.trans (idealBound t (by omega))) (forallFinTwoSignIdentityMap t (powBoundInProof_67 t p.le le_rfl) matrixLog (C.valueNonneg_12 _))
    rw [sub_add_cancel, matrixIdentity_39] at this
    linarith [linearMapAddApply t a a]
  have colIdentity : ∀ u ∈ laurentSeries D.n, ∀ j, 𝐐[D, x] u u ≤ T ^ j → ∀ i, N.A.ad u (elimInProof_5 P i) ∈ laurentSeries D.n ∧
      𝐐[D, x] (N.A.ad u (elimInProof_5 P i)) (N.A.ad u (elimInProof_5 P i)) ≤ T ^ (j + 1) := fun u a j b i =>
    ⟨laurentSeriesMembership a (elimMemLaurentSeries i), (C.mvPowerSeriesDvdDiagonal _ _).trans (forallFinTwoSignIdentityMap t b (S.ackMembership i) (C.valueNonneg_12 _))⟩
  obtain ⟨γ, g1⟩ := z2Impl D x P T Unit (fun _ => N.A.ad u) l S fun _ => colIdentity u w1Impl _ a4Impl
  obtain ⟨γ', g2⟩ := powMemAddSubmonoid D x P T _ (fun j => N.A.ad (γ j)) l S fun j => colIdentity _ (g1.1 j).1 _ (g1.1 j).2.1
  obtain ⟨s0, M, s1, s2⟩ := mvPolynomialEqAeval_2 m g1 g2 e0 d3
  refine ⟨x', ⟨MatrixEncardCondition.maximalIdealIdentity (P := P) ⟨m, t.trans (le_self_pow₀ (by linarith) (by omega)), fun i => (aevalIdentity_5 C x' _).trans
    ((forallFinTwoSignIdentityMap t (i := n + 3) ?_ (S.ackMembership i) (C.valueNonneg_12 _)).trans (idealBound t (by omega)))⟩ fin.le, s0, M,
      Nat.cast_le.1 (s1.trans ((idealBound t (by omega)).trans fin.le)), s2⟩, ⟨m, d1⟩, fun i => (d2 _ ((r i).2 _ m)).1 ?_⟩
  · have := C.addIdentity_46 (x' - x) x
    rw [sub_add_cancel, ← matrixIdentity_37 x (x' - x)] at this
    rw [derivLogDeriv] at d1
    rw [pow_add]
    nlinarith [negMulNegMulAssocLe (yMemPts S.1), normLeHouse l t, pow_le_pow_left₀ zero_le_two t 3, D.n.cast_nonneg (α := ℝ)]
  · have := colIdentityVecMulTransposeEq (r i).1 u x'
    rw [e0, w2Impl, mulVec_zero] at this
    exact this.symm
theorem uncurryInProof_2 : MatrixSubringCondition_34 := fun _ => matrixSubringConstantZero
end PureShimura.InvariantKernel.U
