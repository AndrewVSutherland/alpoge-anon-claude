import P.SiegelModularVarieties.UniformizingMaps.Chart
import P.SiegelModularVarieties.UniformizingMaps.DerivationLeArithmeticAction
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul
set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyFramework
open Matrix Complex Filter Topology Metric SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps
open SiegelModularVarieties (IdealIndRenameBindData MvPolynomialMetricCondition)
open PureShimura.AutomorphicForms (adjoinEqA)

theorem mvPolynomialEqEval {κ : Type} [Fintype κ] {Ω : Set (κ → ℂ)} (op : IsOpen Ω) {𝓗 : Subalgebra ℂ ((κ → ℂ) → ℂ)}
    (analyticAtGtPolynomial : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F Ω) (aevalEqPolynomial : ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) {h : (κ → ℂ) → ℂ} (hh : h ∈ 𝓗) :
    ∃ 𝓠 : Subalgebra ℂ ((κ → ℂ) → ℂ), 𝓗 ≤ 𝓠 ∧ (∀ φ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → AnalyticAt ℂ φ v) ∧
      (∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓠) ∧ ∃ e : ℕ, ∃ F ∈ 𝓗, ∀ v ∈ Ω, h v ≠ 0 → φ v * h v ^ e = F v) ∧
      ∀ φ : (κ → ℂ) → ℂ, ∀ ψ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → φ v * ψ v = h v) → (fun v => (φ v)⁻¹) ∈ 𝓠 := by
  refine ⟨{ carrier := {φ | ∃ e : ℕ, ∃ F ∈ 𝓗, ∀ v ∈ Ω, h v ≠ 0 → φ v * h v ^ e = F v}
            mul_mem' := fun ⟨e, F, a, b⟩ ⟨e', F', a', b'⟩ => ⟨e + e', _, mul_mem a a', fun v x y => by
              rw [Pi.mul_apply, Pi.mul_apply, ← b v x y, ← b' v x y]; ring⟩
            add_mem' := fun ⟨e, F, a, b⟩ ⟨e', F', a', b'⟩ => ⟨e + e', _, add_mem (mul_mem a (pow_mem hh e'))
              (mul_mem a' (pow_mem hh e)), fun v x y => by
                simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, ← b v x y, ← b' v x y]; ring⟩
            algebraMap_mem' := fun c => ⟨0, _, 𝓗.algebraMap_mem c, fun v _ _ => by simp⟩ },
    fun F a => ⟨0, F, a, fun v _ _ => by simp⟩, fun φ ⟨e, F, a, b⟩ => ?_, fun φ ψ ⟨e, F, a, b⟩ k =>
      ⟨e + 1, F, a, fun v x y => by
        rw [← b v x y, pow_succ', ← mul_assoc]
        nth_rewrite 1 [← k v x y]
        rw [inv_mul_cancel_left₀ (left_ne_zero_of_mul (k v x y ▸ y))]⟩⟩
  have ev : ∀ v ∈ Ω, h v ≠ 0 → ∀ᶠ y in 𝓝 v, y ∈ Ω ∧ h y ≠ 0 := fun v x y =>
    Filter.Eventually.and (op.mem_nhds x) ((analyticAtGtPolynomial h hh v x).continuousAt.eventually_ne y)
  have a1 : ∀ v ∈ Ω, h v ≠ 0 → AnalyticAt ℂ φ v := fun v x y =>
    ((analyticAtGtPolynomial F a v x).div ((analyticAtGtPolynomial h hh v x).pow e) (pow_ne_zero e y)).congr ((ev v x y).mono fun u z =>
      (eq_div_of_mul_eq (pow_ne_zero e z.2) (b u z.1 z.2)).symm)
  refine ⟨a1, fun z => ⟨e + e, _, sub_mem (mul_mem (aevalEqPolynomial F a z) (pow_mem hh e)) (mul_mem a (aevalEqPolynomial _ (pow_mem hh e) z)),
    fun v x y => ?_⟩, e, F, a, b⟩
  have : F =ᶠ[𝓝 v] φ * h ^ e := (ev v x y).mono fun u z => (b u z.1 z.2).symm
  simp only [Pi.sub_apply, Pi.mul_apply, this.fderiv_eq, ← b v x y, fderiv_mul (a1 v x y).differentiableAt
    (analyticAtGtPolynomial _ (pow_mem hh e) v x).differentiableAt, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Pi.pow_apply]
  ring
theorem matrixInvDefGt {X n : Type} [Fintype n] [DecidableEq n] {𝓜 : Subalgebra ℂ (X → ℂ)} {f : X → Matrix n n ℂ} (h : SumMemSumFnCondition 𝓜 f)
    (d : (fun v => (f v).det⁻¹) ∈ 𝓜) : SumMemSumFnCondition 𝓜 fun v => (f v)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact h.countableLeIntermediateField.smul d
theorem elimEqCard {N : ℕ} (t : ℂ) (x d : Fin N → ℂ) (J : Matrix (Fin N) (Fin N) ℂ) {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (h0 : W 0 = Fin.cons t d) (h : ∀ k, W k.succ = Fin.cons (x k * t) fun p => t * J k p + x k * d p) :
    W.det = t ^ (N + 1) * J.det := by
  rw [det_eq_of_forall_row_eq_smul_add_const (B := of (Fin.cons (Fin.cons t d) fun k => Fin.cons 0 ((t • J) k)))
    (Fin.cons 0 x) 0 rfl fun i j => by
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [h0]
      · refine Fin.cases ?_ (fun p => ?_) j <;> simp [h], det_succ_column_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun k _ => by simp, pow_succ', mul_assoc t, show t ^ N * J.det = (t • J).det by simp]
  simp only [Fin.val_zero, pow_zero, one_mul, add_zero]
  rfl
theorem mulEqZero_23 {D : Dt} (ch : N.EqvSymCondition) (aut : N.SubfieldCountableCondition) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) :
    (1 - D.natDegreeNeEval_2 D.y₀) * D.e2 (-D.co D.y₀ y) * D.natDegreeNeEval_2 y = 0 := by
  obtain ⟨a1, a2, -⟩ := ((ch D).1 _ AlgImpl.memConnectedComponentInMemMem).2 y hy
  have i := AlgImpl.mulEqOne_11 D.mem (a1 ▸ AlgImpl.mulVecSmulMulVecSubEq D.mem _ : D.ofRealIdentity_2 D.y₀ *ᵥ D.co D.y₀ y = -I • D.co D.y₀ y)
  have g := ((aut D).1 _ (((aut D).2.2 _ AlgImpl.memConnectedComponentInMemMem).2.1 _ a1)).2 (comapIdentity D.y₀)
  refine Matrix.ext_of_mulVec_single fun k => ?_
  have e := AlgImpl.addIdentityMulVecNegEq (AlgImpl.yMemPts_2 hy) (Pi.single k 1)
  have z := AlgImpl.finsuppStrictBound (E := (D.ofRealIdentity_2 y).mulVecLin) (W := (ad D.L ℂ (comapIdentity y - D.e2 (D.co D.y₀ y) *ᵥ comapIdentity D.y₀)).mulVecLin) I_mul_I
    (AlgImpl.expIdentity (AlgImpl.yMemPts_2 hy)) (AlgImpl.shift (a2.2 ▸ AlgImpl.addIdentityMulVecNegEq (AlgImpl.yMemPts_2 hy) _)) e
  rw [mulVecLin_apply, L.subIdentity, sub_mulVec, sub_eq_zero] at z
  rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, zero_mulVec, AlgImpl.vIdentity_6 (y := D.y₀), sub_self]
  rw [← mulVec_smul, ← e, show D.ofRealIdentity_2 y *ᵥ _ = _ from z, mulVec_mulVec _ (D.ofRealIdentity_2 _), mulVec_mulVec _ (D.e2 _), Dt.ofRealIdentity_2,
    ← mul_one (ad D.L ℂ (_ *ᵥ _)), ← mul_eq_one_comm.1 i, ← mul_assoc (ad _ _ _), ← g, ← mul_assoc, ← mul_assoc, i, one_mul]

def arithmeticEqMvPolynomial {N : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (v : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  of fun k p => fderiv ℂ (x k) v (Pi.single p 1)
theorem fderivIdentity_11 {N : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (v w : Fin N → ℂ) (k : Fin N) : fderiv ℂ (x k) v w = (arithmeticEqMvPolynomial x v *ᵥ w) k := by
  conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
section
variable {N n : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (G : (Fin N → ℂ) → FlipCondition n ℂ)
def cBImpl (k : Fin N) (v : Fin N → ℂ) : FlipCondition n ℂ := ∑ p, (arithmeticEqMvPolynomial x v)⁻¹ p k • ((G v)⁻¹ * matrixInProof_35 ℂ G v (Pi.single p 1))
variable {x G} {v : Fin N → ℂ}
theorem matrixEqSum_24 (h : IsUnit (arithmeticEqMvPolynomial x v).det) (h' : IsUnit (G v).det) (w : Fin N → ℂ) :
    matrixInProof_35 ℂ G v w = G v * ∑ k, (arithmeticEqMvPolynomial x v *ᵥ w) k • cBImpl x G k v := by
  simp only [cBImpl, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.mul_sum]
  conv_lhs => rw [pi_eq_sum_univ' w, matrixIdentity_236]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_smul, mul_smul_comm, mul_nonsing_inv_cancel_left _ _ h']
  congr 1
  conv_lhs => rw [← one_mulVec w, ← nonsing_inv_mul _ h, ← mulVec_mulVec]
  generalize arithmeticEqMvPolynomial x v *ᵥ w = u
  simp only [mulVec, dotProduct, mul_comm]
theorem inlInrEq {s : (Fin N → ℂ) → Fin N → ℂ} {z : FlipCondition n ℂ} (morSubalgebraEndGt : DifferentiableAt ℂ s v)
    (h : ∀ u, u = v ∨ u = s v → IsUnit (arithmeticEqMvPolynomial x u).det ∧ IsUnit (G u).det ∧ (∀ k, AnalyticAt ℂ (x k) u) ∧
      ∀ i l, AnalyticAt ℂ (fun y => G y i l) u) (e : ∀ᶠ y in 𝓝 v, G (s y) = z * G y ∧ ∀ k, x k y = x k (s y)) (k : Fin N) :
    cBImpl x G k (s v) = cBImpl x G k v := by
  obtain ⟨a1, a2, -, a4Impl⟩ := h v (.inl rfl)
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ := h _ (.inr rfl)
  have e2 : ∀ w, arithmeticEqMvPolynomial x (s v) *ᵥ fderiv ℂ s v w = arithmeticEqMvPolynomial x v *ᵥ w := fun w => funext fun l => by
    have : x l =ᶠ[𝓝 v] x l ∘ s := e.mono fun y hy => hy.2 l
    rw [← fderivIdentity_11, ← fderivIdentity_11, this.fderiv_eq, fderiv_comp v (b3Impl l).differentiableAt morSubalgebraEndGt]
    rfl
  have e3Impl := matrixEqSum_24 b1Impl b2Impl (fderiv ℂ s v ((arithmeticEqMvPolynomial x v)⁻¹ *ᵥ Pi.single k 1))
  rw [← matrixIdentity_78 (fun i l => (b4Impl i l).differentiableAt) morSubalgebraEndGt, matrixIdentity_84 (e.mono fun _ hy => hy.1), matrixIdentity_258 _ a4Impl,
    matrixEqSum_24 a1 a2, e2, ← mul_assoc, ← e.self_of_nhds.1, mulVec_mulVec, mul_nonsing_inv _ a1, one_mulVec] at e3Impl
  simpa [Pi.single_apply] using (((isUnit_iff_isUnit_det _).2 b2Impl).mul_left_cancel e3Impl).symm
theorem powGt_66 {Ω : Set (Fin N → ℂ)} {𝓠 : Subalgebra ℂ ((Fin N → ℂ) → ℂ)} {h t submoduleInProof_53 : (Fin N → ℂ) → ℂ} {j k' : ℕ}
    {T : Fin N → (Fin N → ℂ) → ℂ} (q1Impl : ∀ φ ∈ 𝓠, ∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓠)
    (q2Impl : ∀ φ : (Fin N → ℂ) → ℂ, ∀ ψ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → φ v * ψ v = h v) → (fun v => (φ v)⁻¹) ∈ 𝓠) (m0 : t ∈ 𝓠)
    (addMembership : ∀ k, T k ∈ 𝓠) (mG : SumMemSumFnCondition 𝓠 G) (prodEqMul : submoduleInProof_53 ∈ 𝓠) (submoduleGt_4 : ∀ v, h v = (G v).det ^ 2 * t v * submoduleInProof_53 v ^ (k' + 1))
    (vAddRingChar : ∀ v ∈ Ω, t v ≠ 0 → submoduleInProof_53 v = t v ^ (N + 1) * (arithmeticEqMvPolynomial (fun k y => T k y / t y) v).det) :
    (∀ k, (fun y => T k y / t y) ∈ 𝓠) ∧ (SumMemSumFnCondition 𝓠 fun v => (t v ^ j)⁻¹ • G v) ∧
      ∀ k, SumMemSumFnCondition 𝓠 (cBImpl (fun k y => T k y / t y) (fun v => (t v ^ j)⁻¹ • G v) k) := by
  have n1 : ∀ v, h v ≠ 0 → t v ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (submoduleGt_4 v ▸ n))
  have m1 := mG.det
  have maxLeMaxRightMap := q2Impl t _ (mul_mem (pow_mem m1 2) (pow_mem prodEqMul (k' + 1))) fun v _ _ => by
    simp only [submoduleGt_4, Pi.mul_apply, Pi.pow_apply]; ring
  have modelInProof : SumMemSumFnCondition 𝓠 fun v => (t v ^ j)⁻¹ • G v := by
    simp only [← inv_pow]
    exact SumMemSumFnCondition.smul (pow_mem maxLeMaxRightMap j) mG
  have sizeInProof := matrixInvDefGt modelInProof (q2Impl _ _ (mul_mem (pow_mem (pow_mem m0 j) n) (mul_mem (mul_mem m1 m0) (pow_mem prodEqMul (k' + 1))))
    fun v _ z => by
      have := n1 v z
      simp only [submoduleGt_4, Pi.mul_apply, Pi.pow_apply, det_smul, Fintype.card_fin, inv_pow]
      clear * - this
      field_simp)
  have valuationBound : ∀ k, (fun y => T k y / t y) ∈ 𝓠 := fun k => by
    simp only [div_eq_mul_inv]
    exact mul_mem (addMembership k) maxLeMaxRightMap
  have lieInProof_5 := matrixInvDefGt (f := arithmeticEqMvPolynomial fun k y => T k y / t y) (fun k p => q1Impl _ (valuationBound k) _) (q2Impl _ _ (mul_mem (pow_mem m0 (N + 1))
    (mul_mem (mul_mem (pow_mem m1 2) m0) (pow_mem prodEqMul k'))) fun v hvImpl z => by
      simp only [submoduleGt_4, Pi.mul_apply, Pi.pow_apply]
      rw [← mul_assoc, mul_comm (det _), ← vAddRingChar v hvImpl (n1 v z)]; ring)
  refine ⟨valuationBound, modelInProof, fun k i l => ?_⟩
  simp only [cBImpl, Matrix.sum_apply]
  exact sumMembership_14 _ fun p => SumMemSumFnCondition.smul (lieInProof_5 p k) (sizeInProof.mul fun i l => q1Impl _ (modelInProof i l) _) i l
theorem fderivIdentity_15 {t : (Fin N → ℂ) → ℂ} {T : Fin N → (Fin N → ℂ) → ℂ} (a0 : AnalyticAt ℂ t v) (a : ∀ k, AnalyticAt ℂ (T k) v)
    (z : t v ≠ 0) {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (h0 : W 0 = Fin.cons (t v) fun p => fderiv ℂ t v (Pi.single p 1))
    (h : ∀ k, W k.succ = Fin.cons (T k v) fun p => fderiv ℂ (T k) v (Pi.single p 1)) :
    W.det = t v ^ (N + 1) * (arithmeticEqMvPolynomial (fun k y => T k y / t y) v).det := by
  refine elimEqCard _ (fun k => T k v / t v) _ _ h0 fun k => ?_
  have : T k =ᶠ[𝓝 v] t * fun y => T k y / t y := (a0.continuousAt.eventually_ne z).mono
    fun y hy => (mul_div_cancel₀ _ hy).symm
  rw [h, div_mul_cancel₀ _ z, this.fderiv_eq, fderiv_mul a0.differentiableAt ((a k).fun_div a0 z).differentiableAt]
  rfl
end

variable {D : Dt} {c : MatrixIsOpenConvexIsConnectedData D} {M : ℕ} (a : D.subMembership M → (Fin c.N → ℂ) → Fin c.N → ℂ) (𝓗 : Subalgebra ℂ ((Fin c.N → ℂ) → ℂ))
def CastGtMulMemCondition (w : ℕ) (F : (Fin c.N → ℂ) → ℂ) : Prop := F ∈ 𝓗 ∧ ∀ γ, ∀ v ∈ c.Ω, F (a γ v) = D.castGt (adjoinEqA D γ.1) (c.pt v) ^ w * F v
variable {a 𝓗} {w w' : ℕ} {F F' : (Fin c.N → ℂ) → ℂ}
theorem CastGtMulMemCondition.mul (x : CastGtMulMemCondition a 𝓗 w F) (y : CastGtMulMemCondition a 𝓗 w' F') : CastGtMulMemCondition a 𝓗 (w + w') (F * F') :=
  ⟨mul_mem x.1 y.1, fun γ v hvImpl => by rw [Pi.mul_apply, Pi.mul_apply, x.2 γ v hvImpl, y.2 γ v hvImpl]; ring⟩
theorem CastGtMulMemCondition.pow (x : CastGtMulMemCondition a 𝓗 w F) (e : ℕ) : CastGtMulMemCondition a 𝓗 (w * e) (F ^ e) :=
  ⟨pow_mem x.1 e, fun γ v hvImpl => by rw [Pi.pow_apply, Pi.pow_apply, x.2 γ v hvImpl, mul_pow, pow_mul]⟩
theorem CastGtMulMemCondition.det {G : (Fin c.N → ℂ) → FlipCondition D.n ℂ} (m : SumMemSumFnCondition 𝓗 G)
    (e : ∀ γ, ∀ v ∈ c.Ω, G (a γ v) = D.castGt (adjoinEqA D γ.1) (c.pt v) ^ w • (adjoinEqA D γ.1 * G v)) :
    CastGtMulMemCondition a 𝓗 (w * (D.n * 2)) ((fun v => (G v).det) ^ 2) := ⟨pow_mem m.det 2, fun γ v hvImpl => by
  have : (adjoinEqA D γ.1).det ^ 2 = 1 := by
    rw [adjoinEqA, ← Int.cast_det, ← Int.cast_pow, Int.isUnit_sq (Matrix.isUnits_det_units _), Int.cast_one]
  rw [Pi.pow_apply, Pi.pow_apply, e γ v hvImpl, det_smul, det_mul, Fintype.card_fin, mul_pow, mul_pow, this, one_mul, ← pow_mul,
    ← pow_mul]⟩
theorem CastGtMulMemCondition.ackBound {h φ : (Fin c.N → ℂ) → ℂ} {e : ℕ} (x : CastGtMulMemCondition a 𝓗 w h) (m : F ∈ 𝓗) (b : ∀ v ∈ c.Ω, h v ≠ 0 → φ v * h v ^ e = F v)
    (i : ∀ γ, ∀ v ∈ c.Ω, h v ≠ 0 → a γ v ∈ c.Ω ∧ h (a γ v) ≠ 0 ∧ φ (a γ v) = φ v) : CastGtMulMemCondition a 𝓗 (w * (e + 1)) (F * h) :=
  ⟨mul_mem m x.1, fun γ v hvImpl => by
    rw [Pi.mul_apply, Pi.mul_apply]
    by_cases n : h v = 0
    · rw [x.2 γ v hvImpl, n, mul_zero, mul_zero, mul_zero, mul_zero]
    · obtain ⟨i1Impl, i2Impl, i3Impl⟩ := i γ v hvImpl n
      rw [← b v hvImpl n, ← b _ i1Impl i2Impl, i3Impl, x.2 γ v hvImpl, pow_mul]
      ring⟩

theorem pre (rangeMemSubring : AutomorphicForms.AtTopDetCondition) (minpolyIdentity : CharZeroCardCondition) (analyticAtLeTrans : SubringMatrixCondition) {ρ TotalDegreeValuationSubringCondition matrixInProof_24} (integrableGt : ArithmeticActionMvPolynomial c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24)
    (h₁ : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ AnalyticAt ℂ (a γ) v) {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯} (hM : 0 < M)
    (h3 : 3 ∣ M) (hB : D.Base M θ 𝒯) (c₀ : κ) (f : Fin c.N → κ) {v1} (hv1 : v1 ∈ c.Ω) :
    ∃ (G : (Fin c.N → ℂ) → FlipCondition D.n ℂ) (μ h : (Fin c.N → ℂ) → ℂ), AnalyticOnNhdMatrixCondition ℂ G c.Ω ∧ AnalyticOnNhd ℂ μ c.Ω ∧ AnalyticOnNhd ℂ h c.Ω ∧
      (∀ v ∈ c.Ω, (1 - D.natDegreeNeEval_2 (c.pt v)) * G v * D.natDegreeNeEval_2 D.y₀ = 0 ∧ ∀ γ, ∃ s : ℂ, s ≠ 0 ∧ G (a γ v) = s • (adjoinEqA D γ.1 * G v)) ∧
      (θ (c.pt v1) c₀ ≠ 0 → IsUnit (arithmeticEqMvPolynomial (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v1).det → h v1 ≠ 0) ∧
      (∀ v ∈ c.Ω, h v ≠ 0 → (μ v ≠ 0 ∧ (G v).det ≠ 0) ∧ IsUnit (arithmeticEqMvPolynomial (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
        IsUnit ((μ v)⁻¹ • G v).det) ∧ ∀ k i l, ∃ Q Q' : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, h v ≠ 0 →
        AnalyticAt ℂ (fun y => cBImpl (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) (fun v => (μ v)⁻¹ • G v) k y i l) v ∧
        MvPolynomial.eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt v)) Q' ≠ 0 ∧
        cBImpl (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) (fun v => (μ v)⁻¹ • G v) k v i l =
          MvPolynomial.eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt v)) Q * (MvPolynomial.eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt v)) Q')⁻¹ := by
  obtain ⟨𝓗, hH, aevalEqPolynomial, -, differentiableAtGtTop⟩ := minpolyIdentity D c
  have pXImpl := fun v hvImpl => (c.bij.1 v hvImpl).1
  have analyticAtGtPolynomial : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((differentiableAtGtTop _).1 ((hH F).1 h).1).congr c.op.1 fun v hvImpl => congrArg F (c.bij.1 v hvImpl).2
  have up : ∀ φ ∈ D.castGtDet, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (powGtMem h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have f1 : ∀ {w φ}, D.subringInProof_4 M w φ → CastGtMulMemCondition a 𝓗 w fun v => φ (c.pt v) := fun {_ φ} h => ⟨up _ h.1, fun γ v hvImpl =>
    (congrArg φ (integrableGt.mvPolynomialEqAeval γ hvImpl)).trans (h.2 _ γ.2 _ (pXImpl v hvImpl))⟩
  obtain ⟨k₀, mvPolynomialInProof, full⟩ := hB.full
  have f2 : ∀ {w F}, CastGtMulMemCondition a 𝓗 (k₀ * w) F → ∃ Q : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      F v = θ (c.pt v) c₀ ^ w * MvPolynomial.eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt v)) Q := fun {w F} x => by
    obtain ⟨Q, q1Impl, q2Impl⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x.1, fun γ hγ y hy => by
      have := x.2 ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      rwa [(integrableGt.1 _ _).1, (c.bij.2 y hy).2.1] at this⟩
    refine ⟨Q, fun v hvImpl n => ?_⟩
    rw [← OptimalSubvarieties.UniformizingMaps.mvPolynomialIdentity_2 q1Impl, ← congrArg F (c.bij.1 v hvImpl).2, q2Impl _ (pXImpl v hvImpl)]
    exact congrArg (MvPolynomial.eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)
  have subringInProof_505 : ∀ k, D.subringInProof_4 M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have hCastGtIdentity_2 : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.castGt (adjoinEqA D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => (f1 (subringInProof_505 k)).2
  have hMvPolynomialIsHomogeneous := fun k => (f1 (subringInProof_505 k)).1
  have j0Impl : ∀ γ : D.subMembership M, ∀ v ∈ c.Ω, D.castGt (adjoinEqA D γ.1) (c.pt v) ≠ 0 := fun γ v hvImpl z => hB.model.ne _ (pXImpl _ (h₁ γ v hvImpl).1)
    (funext fun k => (hCastGtIdentity_2 k γ v hvImpl).trans (by rw [z, zero_pow mvPolynomialInProof.ne', zero_mul]; rfl))
  obtain ⟨j, subgroupInProof_15, g1, g2, continuousLinearMapInProof⟩ := ((tendsto_id.const_mul_atTop' mvPolynomialInProof).eventually (rangeMemSubring D M hM h3 _ (pXImpl _ hv1))).exists
  have subgroupInProof_2 : ∀ γ, ∀ v ∈ c.Ω, subgroupInProof_15 (c.pt (a γ v)) = D.castGt (adjoinEqA D γ.1) (c.pt v) ^ (k₀ * j) • (adjoinEqA D γ.1 * subgroupInProof_15 (c.pt v)) :=
    fun γ v hvImpl => (congrArg subgroupInProof_15 (integrableGt.mvPolynomialEqAeval γ hvImpl)).trans ((continuousLinearMapInProof _ (pXImpl v hvImpl)).2 _ γ.2)
  have mG : SumMemSumFnCondition 𝓗 fun v => subgroupInProof_15 (c.pt v) := fun i l => up _ (g1 i l)
  obtain ⟨submoduleInProof_53, submoduleInProof_37, vAddRingChar⟩ : ∃ submoduleInProof_53, CastGtMulMemCondition a 𝓗 ((c.N + 1) * k₀ + 1) submoduleInProof_53 ∧ ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      submoduleInProof_53 v = θ (c.pt v) c₀ ^ (c.N + 1) * (arithmeticEqMvPolynomial (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det :=
    ⟨_, f1 (analyticAtLeTrans D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => subringInProof_505 _), fun v hvImpl n => by
      rw [(c.bij.1 v hvImpl).2]
      exact fderivIdentity_15 (analyticAtGtPolynomial _ (hMvPolynomialIsHomogeneous c₀) v hvImpl) (fun k => analyticAtGtPolynomial _ (hMvPolynomialIsHomogeneous (f k)) v hvImpl) n rfl fun _ => rfl⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero mvPolynomialInProof.ne'
  obtain ⟨h, w, baseSuppIdentity, submoduleGt_4⟩ : ∃ h w, CastGtMulMemCondition a 𝓗 ((k' + 1) * w) h ∧
      ∀ v, h v = (subgroupInProof_15 (c.pt v)).det ^ 2 * θ (c.pt v) c₀ * submoduleInProof_53 v ^ (k' + 1) :=
    ⟨_, j * (D.n * 2) + 1 + ((c.N + 1) * (k' + 1) + 1), cast (congrArg (CastGtMulMemCondition a 𝓗 · _) (by ring))
      (((CastGtMulMemCondition.det mG subgroupInProof_2).mul (f1 (subringInProof_505 c₀))).mul (submoduleInProof_37.pow (k' + 1))), fun _ => rfl⟩
  clear f1 subringInProof_505 full hH differentiableAtGtTop up rangeMemSubring minpolyIdentity analyticAtLeTrans
  obtain ⟨𝓠, le, q1Impl, q2Impl⟩ := mvPolynomialEqEval c.op.1 analyticAtGtPolynomial aevalEqPolynomial baseSuppIdentity.1
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap⟩ := powGt_66 (j := j) (G := fun v => subgroupInProof_15 (c.pt v)) (fun φ x => (q1Impl φ x).2.1) q2Impl (le (hMvPolynomialIsHomogeneous c₀))
    (fun k => le (hMvPolynomialIsHomogeneous (f k))) (fun i l => le (mG i l)) (le submoduleInProof_37.1) submoduleGt_4 vAddRingChar
  have n1 : ∀ v, h v ≠ 0 → θ (c.pt v) c₀ ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (submoduleGt_4 v ▸ n))
  have n2Impl : ∀ v ∈ c.Ω, h v ≠ 0 → (θ (c.pt v) c₀ ^ j ≠ 0 ∧ (subgroupInProof_15 (c.pt v)).det ≠ 0) ∧
      IsUnit (arithmeticEqMvPolynomial (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
      IsUnit ((θ (c.pt v) c₀ ^ j)⁻¹ • subgroupInProof_15 (c.pt v)).det := fun v hvImpl n => by
    have x := pow_ne_zero j (n1 v n)
    have y := n1 v n
    rw [submoduleGt_4, vAddRingChar v hvImpl y] at n
    have z := (pow_ne_zero_iff two_ne_zero).1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
    exact ⟨⟨x, z⟩, (right_ne_zero_of_mul ((pow_ne_zero_iff k'.succ_ne_zero).1 (right_ne_zero_of_mul n))).isUnit,
      ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero x)) z)).isUnit⟩
  refine ⟨fun v => subgroupInProof_15 (c.pt v), fun v => θ (c.pt v) c₀ ^ j, h, fun i l => analyticAtGtPolynomial _ (mG i l), analyticAtGtPolynomial _ (pow_mem (hMvPolynomialIsHomogeneous c₀) j), analyticAtGtPolynomial _ baseSuppIdentity.1,
    fun v hvImpl => ⟨(continuousLinearMapInProof _ (pXImpl v hvImpl)).1, fun γ => ⟨_, pow_ne_zero _ (j0Impl γ v hvImpl), subgroupInProof_2 γ v hvImpl⟩⟩, fun x y => ?_, n2Impl, fun k i l => ?_⟩
  · rw [submoduleGt_4, vAddRingChar v1 hv1 x]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) x) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ x) y.ne_zero))
  obtain ⟨a1, -, e, F, mF, iooCarrier⟩ := q1Impl _ (maxLeMaxRightMap k i l)
  obtain ⟨Q', p2⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ baseSuppIdentity.pow (e + 1))
  obtain ⟨Q, p1⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ baseSuppIdentity.ackBound mF iooCarrier fun γ v hvImpl n => by
    have n' : h (a γ v) ≠ 0 := (baseSuppIdentity.2 γ v hvImpl).trans_ne (mul_ne_zero (pow_ne_zero _ (j0Impl γ v hvImpl)) n)
    have k := fun u hu z => And.intro (n2Impl u hu z).2.1 (And.intro (n2Impl u hu z).2.2
      (And.intro (fun k => (q1Impl _ (m1 k)).1 u hu z) fun i l => (q1Impl _ (prodEqMul i l)).1 u hu z))
    refine ⟨(h₁ γ v hvImpl).1, n', congrFun (congrFun (inlInrEq (z := adjoinEqA D γ.1) (h₁ γ v hvImpl).2.differentiableAt
      (by rintro _ (rfl | rfl); exacts [k _ hvImpl n, k _ (h₁ γ v hvImpl).1 n'])
      (mem_of_superset (c.op.1.mem_nhds hvImpl) fun y hy => ⟨?_, fun k => ?_⟩) _) i) l⟩
    · have := pow_ne_zero ((k' + 1) * j) (j0Impl γ y hy)
      beta_reduce
      rw [subgroupInProof_2 γ y hy, hCastGtIdentity_2 c₀ γ y hy, mul_pow, ← pow_mul, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ this]
    · beta_reduce
      rw [hCastGtIdentity_2 _ γ y hy, hCastGtIdentity_2 _ γ y hy, mul_div_mul_left _ _ (pow_ne_zero _ (j0Impl γ y hy))])
  refine ⟨Q, Q', fun v hvImpl n => ?_⟩
  have nz := right_ne_zero_of_mul ((p2 v hvImpl (n1 v n)).symm.trans_ne (pow_ne_zero (e + 1) n))
  refine ⟨a1 v hvImpl n, nz, (eq_mul_inv_iff_mul_eq₀ nz).2 (mul_left_cancel₀ (pow_ne_zero (w * (e + 1)) (n1 v n)) ?_)⟩
  rw [← p1 v hvImpl (n1 v n), mul_left_comm, ← p2 v hvImpl (n1 v n), Pi.mul_apply, Pi.pow_apply, ← iooCarrier v hvImpl n, pow_succ, mul_assoc]

theorem mulEqPosDef : InlInrSubringCondition := by
  intro _ _ n0 ch aut rangeMemSubring minpolyIdentity analyticAtLeTrans coeffNeEval D c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt κ _ θ 𝒯 U P c₀ f hM h3 hB hP hU v1 hv1 inj
  have sub : ∀ v ∈ U.Ω, v ∈ c.Ω := U.arrGt_2 1 (one_mem _)
  obtain ⟨G, μ, h, a1, a2, a3, b1Impl, b2Impl, b3Impl, b4Impl⟩ := pre rangeMemSubring minpolyIdentity analyticAtLeTrans integrableGt
    (fun γ v hvImpl => ⟨((h₁ v hvImpl).2 γ).1, ((h₁ v hvImpl).2 γ).2.1⟩) hM h3 hB c₀ f (sub _ hv1)
  have impMulDivCan : ∀ v ∈ U.Ω, ∀ k w, fderiv ℂ (fun y => U.x y (some (f k))) v w =
      (arithmeticEqMvPolynomial (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v *ᵥ w) k := fun v hvImpl k w =>
    (DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (mem_of_superset (U.isOpen.mem_nhds hvImpl)
      fun y hy => (hU y hy).2 (f k))) w).trans (fderivIdentity_11 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v w k)
  have generalPositionGt : ∀ v ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v) ↔
      IsUnit (arithmeticEqMvPolynomial (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det := fun v hvImpl => by
    rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (U.analyticAtGtPolynomial v hvImpl) _).differentiableAt, ← isUnit_iff_isUnit_det,
      ← mulVec_injective_iff_isUnit]
    exact iff_of_eq (congrArg _ (funext fun w => funext fun k => impMulDivCan v hvImpl k w))
  have al : ∀ l, PolynomialMvPolynomialCondition_2 {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => U.x v l := fun l =>
    (coeffNeEval _ _ U P (fun p => some (f p)) hP l).imp fun _ z => ⟨z.1, fun v hvImpl => z.2 v hvImpl.1⟩
  refine ⟨⟨G, μ, fun p => some (f p), {v ∈ U.Ω | h v ≠ 0}, _, fun i l => (a1 i l).mono sub, fun γ _ v hvImpl => ?_,
    fun v hvImpl => ?_, isOpen_iff_mem_nhds.2 fun v hvImpl => Filter.Eventually.and (U.isOpen.mem_nhds hvImpl.1)
      ((a3 v (sub v hvImpl.1)).continuousAt.eventually_ne hvImpl.2), ⟨hv1, b2Impl (hU _ hv1).1 ((generalPositionGt _ hv1).1 inj)⟩, fun _ hvImpl => hvImpl.1,
    fun v hvImpl => (generalPositionGt v hvImpl.1).2 (b3Impl v (sub v hvImpl.1) hvImpl.2).2.1, fun v hvImpl => a2 v (sub v hvImpl.1),
    fun v hvImpl => (b3Impl v (sub v hvImpl.1) hvImpl.2).1, fun k i l v hvImpl => (b4Impl k i l).elim fun _ x => x.elim fun _ y =>
      (y v (sub v hvImpl.1) hvImpl.2).1, fun v hvImpl z => (matrixEqSum_24 (b3Impl v (sub v hvImpl.1) hvImpl.2).2.1 (b3Impl v (sub v hvImpl.1) hvImpl.2).2.2 z).trans
        (congrArg _ (Finset.sum_congr rfl fun k _ => congrArg (· • _) (impMulDivCan v hvImpl.1 k z).symm)), al, fun k i l => ?_⟩, rfl⟩
  · rw [submoduleIdentity_12 γ (sub v hvImpl)]
    exact ((b1Impl v (sub v hvImpl)).2 γ).imp fun s x => ⟨x.1, x.2.trans
      (congrArg (fun z : FlipCondition D.n ℤ => s • (z.map (Int.cast : ℤ → ℂ) * G v)) (integrableGt.1 γ v).2.symm)⟩
  · have e := (b1Impl v (sub v hvImpl)).1
    have hvImpl := sub v hvImpl
    change (1 - D.natDegreeNeEval_2 D.y₀) * matrixInProof_24.map (MvPolynomial.eval v) * G v * D.natDegreeNeEval_2 D.y₀ = 0
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    rw [(integrableGt.2 v).2, ← c.co hvImpl, mul_assoc, e, ← mul_assoc, mulEqZero_23 ch aut (c.bij.1 v hvImpl).1, zero_mul]
  · obtain ⟨Q, Q', p⟩ := b4Impl k i l
    obtain ⟨r1, -, r2, addBound, -⟩ := n0 _ _ {v ∈ U.Ω | h v ≠ 0} fun v p => U.x v (some (f p))
    have ar : ∀ k, PolynomialMvPolynomialCondition_2 {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt v) k := fun k =>
      (al (some k)).imp fun _ z => ⟨z.1, fun v hvImpl => (congrArg _ ((hU v hvImpl.1).2 k).symm).trans (z.2 v hvImpl)⟩
    exact (r2 _ _ (r1 _ _ Q ar) (addBound _ (r1 _ _ Q' ar) fun v hvImpl => (p v (sub v hvImpl.1) hvImpl.2).2.1)).2.imp fun R z =>
      ⟨z.1, fun v hvImpl => (congrArg _ (p v (sub v hvImpl.1) hvImpl.2).2.2).trans (z.2 v hvImpl)⟩
end PureShimura.MonodromyFramework
