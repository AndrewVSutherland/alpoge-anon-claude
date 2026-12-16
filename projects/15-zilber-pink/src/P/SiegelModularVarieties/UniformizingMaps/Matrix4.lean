import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.StabTrace
import P.SiegelModularVarieties.UniformizingMaps.MatrixMulAssoc
import P.SiegelModularVarieties.UniformizingMaps.SymFromRows
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition

theorem hconnLoc : LiftExpConditionCondition := by
  intro coreInProof_9 G d e _ _ h S Γ hc hconn φ han hz p hp
  obtain ⟨r, hr, 𝓑, -, hB, hs⟩ := hc.loc p.1 (hc.mem p hp).1
  obtain ⟨-, -, σ, hσ, -⟩ := hs p hp (mem_ball_self hr)
  obtain ⟨h1, h2⟩ := hB σ hσ
  have hd : ∀ w ∈ ball p.1 r, DifferentiableAt ℝ (fun y => φ (y, σ y)) w := fun w hw =>
    (AnalyticAt.comp (f := fun y => (y, σ y)) (han _ (h2 w hw))
      (analyticAt_id.prod (h1 w hw).restrictScalars)).differentiableAt
  have h0 : Set.EqOn (fderiv ℝ fun y => φ (y, σ y)) 0 (ball p.1 r) := fun w hw => ContinuousLinearMap.ext fun z => by
    have hl : AnalyticAt ℂ (fun t : ℂ => w + t • z) 0 := by fun_prop
    have e0 : w + (0 : ℂ) • z = w := by simp
    have hw' : w + (0 : ℂ) • z ∈ ball p.1 r := by rwa [e0]
    have h3 := hz (fun t => (w + t • z, σ (w + t • z))) (hl.prod (AnalyticAt.comp_of_eq (h1 w hw) hl e0))
      ((hl.continuousAt.eventually (isOpen_ball.mem_nhds hw')).mono fun t ht => h2 _ ht)
    have h4 : HasFDerivAt (fun t : ℂ => w + t • z) (((ContinuousLinearMap.id ℂ ℂ).smulRight z).restrictScalars ℝ) 0 :=
      (((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const z).const_add w).restrictScalars ℝ
    have h5 := (HasFDerivAt.comp (f := fun t : ℂ => w + t • z) 0 (hd _ hw').hasFDerivAt h4).fderiv
    rw [show (fun t : ℂ => φ (w + t • z, σ (w + t • z))) = (fun y => φ (y, σ y)) ∘ fun t : ℂ => w + t • z from rfl,
      h5] at h3
    simpa using h3
  have key := coreInProof_9 G d e h S Γ hc hconn (fun q => ((φ q - φ (p.1, σ p.1) : ℝ) : ℂ))
    (fun q hq => (ofRealCLM.analyticAt _).comp ((han q hq).sub analyticAt_const))
    ⟨p.1, σ, (h1 _ (mem_ball_self hr)).continuousAt, Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw =>
      ⟨h2 w hw, by
        rw [isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
          (fun w hw => (hd w hw).differentiableWithinAt) h0 hw (mem_ball_self hr), sub_self, ofReal_zero]⟩⟩
  intro q hq
  rw [sub_eq_zero.1 (ofReal_eq_zero.1 (key p hp)), sub_eq_zero.1 (ofReal_eq_zero.1 (key q hq))]

section
variable {E E' m n m' n' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

theorem analyticAtRestrictScalarsGt {f : E → Matrix m n ℝ} {s : Set E} (hf : AnalyticOnNhdMatrixCondition ℝ f s) {β : E' → E} {u : E'} (hβ : AnalyticAt ℂ β u)
    (hu : β u ∈ s) : AnalyticOnNhdMatrixCondition ℝ (fun t => f (β t)) {u} := fun i j _ hx =>
  hx ▸ AnalyticAt.comp (f := β) (hf i j _ hu) hβ.restrictScalars

theorem matrixIdentity_824 {f : E → Matrix m n ℝ} {s : Set E} (hf : AnalyticOnNhdMatrixCondition ℝ f s) {β : ℂ → E} {u : ℂ} (hβ : AnalyticAt ℂ β u)
    (hu : β u ∈ s) (w : ℂ) : matrixInProof_35 ℝ (fun t => f (β t)) u w = matrixInProof_35 ℝ f (β u) (fderiv ℂ β u w) ∧
      matrixInProof_35 ℝ (fun t => f (β t)) u (I * w) = matrixInProof_35 ℝ f (β u) (I • fderiv ℂ β u w) := by
  have h := fun w => matrixIdentity_78 (fun i j => (hf i j _ hu).differentiableAt) (hβ.differentiableAt.restrictScalars ℝ) w
  rw [hβ.differentiableAt.fderiv_restrictScalars ℝ] at h
  exact ⟨h w, by rw [← map_smul]; exact h _⟩

theorem matrixIdentity_501 [Fintype m] [Fintype n] (T : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) {f : E → Matrix m n ℝ} {s : Set E}
    (hf : AnalyticOnNhdMatrixCondition ℝ f s) : AnalyticOnNhdMatrixCondition ℝ (fun x => T (f x)) s ∧ ∀ x ∈ s, ∀ w, matrixInProof_35 ℝ (fun x => T (f x)) x w = T (matrixInProof_35 ℝ f x w) :=
  ⟨fun i j x hx => analyticAtGt_3 ((entryLinearMap ℝ ℝ i j).comp T) fun a b => hf a b x hx, fun x hx w => by
    ext i j
    exact fderivEqMatrix ((entryLinearMap ℝ ℝ i j).comp T) (fun a b => (hf a b x hx).differentiableAt) w⟩
end

theorem analyticAtGt_15 {G g : ℕ} {d e : Type} [Fintype d] [Fintype e] {S : Set (inrIdentitySubmodule G d e)} {Γ : Subgroup (submoduleAddSubmonoid G)}
    (X : PderivGtCondition S Γ g) {q : inrIdentitySubmodule G d e} (hq : q ∈ S) : AnalyticAt ℂ (fun q : inrIdentitySubmodule G d e => X.pr q.2.1) q :=
  AnalyticAt.comp (f := fun q : inrIdentitySubmodule G d e => q.2.1) (X.analyticAtGtPolynomial q hq).1 (analyticAt_fst.comp analyticAt_snd)

theorem hconnSubmodule : AlgebrConditionCondition := by
  intro u1 _ hValuationSubringGtPowerSeries coreInProof_29 k4 totalDegreeEqElim G d e _ _ h S Γ hc hconn g X p _ _ R K hK
  let Λ : Submodule ℤ (p → ℤ) := (K.restrictScalars ℤ).comap ((Int.castAddHom ℚ).toIntLinearMap.compLeft p)
  have hΛ : ∀ b, b ∈ Λ ↔ (fun i => (b i : ℚ)) ∈ K := fun _ => Iff.rfl
  have hst : ∀ γ : Γ, ∀ b ∈ Λ, R.ρ (X.π γ) *ᵥ b ∈ Λ := fun γ b hb => by
    rw [hΛ]
    convert hK γ _ ((hΛ b).1 hb) using 1
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨r, B, hB, hinj, hC⟩ := coreInProof_29 p Λ
  set B' := B.map (Int.cast : ℤ → ℝ) with hB'
  have hcol : ∀ j, (fun i => B i j) ∈ Λ := fun j => (hB _).2 ⟨Pi.single j 1, by rw [mulVec_single_one]; rfl⟩
  have hran : ∀ b ∈ Λ, (fun i => (b i : ℝ)) ∈ LinearMap.range B'.mulVecLin := fun b hb => by
    obtain ⟨k, rfl⟩ := (hB b).1 hb
    refine ⟨fun j => (k j : ℝ), funext fun i => ?_⟩
    simp [hB', mulVec, dotProduct]
  have hspImpl : Submodule.span ℝ ((fun (x : p → ℚ) i => (x i : ℝ)) '' (K : Set (p → ℚ))) =
      LinearMap.range B'.mulVecLin := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨⟨n, hn⟩, h1⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
      choose b hb using h1
      have hb' : ∀ i, (b i : ℚ) = n * x i := fun i => by simpa using hb i
      have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hn)
      have := (LinearMap.range B'.mulVecLin).smul_mem (n : ℝ)⁻¹
        (hran b ((hΛ b).2 (by rw [funext hb']; exact K.smul_mem (n : ℚ) hx)))
      refine Set.mem_of_eq_of_mem (funext fun i => ?_) this
      have h2 : (b i : ℝ) = n * x i := by exact_mod_cast hb' i
      simp [h2, hn']
    · rw [range_mulVecLin]
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨_, (hΛ _).1 (hcol j), funext fun i => by simp [hB']⟩
  let L : Submodule ℝ (matrixSymplecticGroup g ℝ) := (LinearMap.range (mulLeftLinearMap (Fin r) ℝ B')).comap
    ((mulRightLinearMap p ℝ B').comp R.matrixInProof_114)
  have hL : ∀ q ∈ S, ∀ q' ∈ S, castAddNatAdd (X.pr q.2.1) - castAddNatAdd (X.pr q'.2.1) ∈ L := fun q hq q' hq' => by
    choose c hc' using fun j => Submodule.span_le.2 (Set.image_subset_iff.2 hran)
      (k4 G d e h S Γ hc hconn g X p R Λ hst q hq q' hq' _ (hcol j))
    exact ⟨of fun k j => c j k, by ext i j; exact congrFun (hc' j) i⟩
  have aH : AnalyticOnNhdMatrixCondition ℝ (fun v => matrixMvPolynomial_6 R.Hp (castAddNatAdd v)) (submoduleInProof_11 g) := fun i j v hvImpl =>
    AnalyticAt.aeval_mvPolynomial (f := fun v (x : nonUnitalSubalgebra g × nonUnitalSubalgebra g) => castAddNatAdd v x.1 x.2)
      (fun x => (hValuationSubringGtPowerSeries g).2.1 x.1 x.2 v hvImpl) (R.Hp i j)
  let M : submoduleInProof_9 g → Matrix (Fin r) p ℝ := fun v => B'ᵀ * matrixMvPolynomial_6 R.Hp (castAddNatAdd v)
  let Ψ : submoduleInProof_9 g → Matrix (Fin r) p ℝ := fun v => (M v * B')⁻¹ * M v
  obtain ⟨elimInProof_8, hElimMatrixIdentity⟩ := matrixIdentity_501 (mulLeftLinearMap p ℝ B'ᵀ) aH
  obtain ⟨aG, instLogDetMax⟩ := matrixIdentity_501 (mulRightLinearMap (Fin r) ℝ B') (f := M) elimInProof_8
  have hG : ∀ v ∈ submoduleInProof_11 g, (M v * B').PosDef := fun v hvImpl => (R.pos v hvImpl).conjTranspose_mul_mul_same hinj
  have hu : ∀ v ∈ submoduleInProof_11 g, IsUnit (M v * B').det := fun v hvImpl => (hG v hvImpl).det_pos.ne'.isUnit
  have hAnalyticAtIdentity : AnalyticOnNhdMatrixCondition ℝ Ψ (submoduleInProof_11 g) := ((u1 ℝ _ _).1 _ _ _ _ M
    (((u1 ℝ _ _).2.2 _ (fun v => M v * B') aG).2.2 fun v hvImpl => (hu v hvImpl).ne_zero) elimInProof_8).1
  have hMetricIdentity_9 : ∀ v ∈ submoduleInProof_11 g, ∀ w, matrixInProof_35 ℝ castAddNatAdd v (I • w) ∈ L → matrixInProof_35 ℝ Ψ v w = 0 := by
    rintro v hvImpl w ⟨C, hC'⟩
    have ev := (hValuationSubringGtPowerSeries g).1.mem_nhds hvImpl
    have h1 : matrixInProof_35 ℝ M v w = Cᵀ * M v := by
      have h2 : (matrixInProof_35 ℝ (fun v => matrixMvPolynomial_6 R.Hp (castAddNatAdd v)) v w)ᵀ = matrixInProof_35 ℝ (fun v => matrixMvPolynomial_6 R.Hp (castAddNatAdd v)) v w :=
        matrixIdentity_84 (f := fun v => (matrixMvPolynomial_6 R.Hp (castAddNatAdd v))ᵀ) (Filter.mem_of_superset ev fun y hy => (R.pos y hy).1.eq) w
      have h3 : B' * C = R.matrixInProof_114 (matrixInProof_35 ℝ castAddNatAdd v (I • w)) * B' := hC'
      refine (hElimMatrixIdentity v hvImpl w).trans ?_
      rw [mulLeftLinearMap_apply, ← h2, R.aevalEqPolynomial v hvImpl, transpose_mul, ← Matrix.mul_assoc, ← transpose_mul, ← h3,
        transpose_mul, show (matrixMvPolynomial_6 R.Hp (castAddNatAdd v))ᵀ = _ from (R.pos v hvImpl).1.eq, Matrix.mul_assoc]
    have h4 : ∀ y ∈ submoduleInProof_11 g, M y * B' * Ψ y = M y := fun y hy => mul_nonsing_inv_cancel_left _ _ (hu y hy)
    have h5 := ((u1 ℝ _ _).1 _ _ _ (fun v => M v * B') Ψ aG hAnalyticAtIdentity).2 v hvImpl w
    rw [matrixIdentity_84 (f' := M) (Filter.mem_of_superset ev h4), show matrixInProof_35 ℝ (fun v => M v * B') v w = _ from instLogDetMax v hvImpl w, h1,
      mulRightLinearMap_apply, Matrix.mul_assoc Cᵀ, Matrix.mul_assoc Cᵀ, h4 v hvImpl, left_eq_add] at h5
    rw [← nonsing_inv_mul_cancel_left _ (matrixInProof_35 ℝ Ψ v w) (hu v hvImpl), h5, Matrix.mul_zero]
  obtain ⟨q0, hq0Impl⟩ := hconn.nonempty
  have hΨ : ∀ q ∈ S, Ψ (X.pr q0.2.1) = Ψ (X.pr q.2.1) := fun q hq => by
    ext i j
    refine totalDegreeEqElim G d e h S Γ hc hconn.isPreconnected (fun q => Ψ (X.pr q.2.1) i j)
      (fun q hq => analyticAtRestrictScalarsGt hAnalyticAtIdentity (analyticAtGt_15 X hq) (X.analyticAtGtPolynomial q hq).2 i j q rfl) (fun β hβ hS => ?_) q0 hq0Impl q hq
    have h0 := hS.self_of_nhds
    have hτ : AnalyticAt ℂ (fun t => X.pr (β t).2.1) 0 := AnalyticAt.comp (f := β) (analyticAtGt_15 X h0) hβ
    have h1 := matrixMemL L (fun i j => (analyticAtRestrictScalarsGt (hValuationSubringGtPowerSeries g).2.1 hτ (X.analyticAtGtPolynomial _ h0).2 i j 0 rfl).differentiableAt) _
      (hS.mono fun t ht => hL _ ht _ h0) (I * 1)
    rw [(matrixIdentity_824 (hValuationSubringGtPowerSeries g).2.1 hτ (X.analyticAtGtPolynomial _ h0).2 1).2] at h1
    exact congrFun (congrFun ((matrixIdentity_824 hAnalyticAtIdentity hτ (X.analyticAtGtPolynomial _ h0).2 1).1.trans (hMetricIdentity_9 _ (X.analyticAtGtPolynomial _ h0).2 _ h1)) i) j
  have logHeightInProof_8 : Ψ (X.pr q0.2.1) * B' = 1 := by
    rw [Matrix.mul_assoc]
    exact nonsing_inv_mul _ (hu _ (X.analyticAtGtPolynomial _ hq0Impl).2)
  have hsy : ∀ q ∈ S, (matrixMvPolynomial_6 R.Hp (castAddNatAdd (X.pr q.2.1)) * (B' * Ψ (X.pr q0.2.1))).IsSymm := fun q hq => by
    have h1 : (matrixMvPolynomial_6 R.Hp (castAddNatAdd (X.pr q.2.1)))ᵀ = _ := (R.pos _ (X.analyticAtGtPolynomial q hq).2).1.eq
    have h2 : ((M (X.pr q.2.1) * B')⁻¹)ᵀ = _ := (hG _ (X.analyticAtGtPolynomial q hq).2).inv.1.eq
    rw [hΨ q hq, IsSymm]
    simp only [Ψ, transpose_mul, h2]
    simp only [M, transpose_mul, transpose_transpose, h1, Matrix.mul_assoc]
  generalize Ψ (X.pr q0.2.1) = ψ at logHeightInProof_8 hsy
  have hfix : ∀ (k : Type) (C : Matrix (Fin r) k ℝ), B' * ψ * (B' * C) = B' * C := fun k C => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ψ, logHeightInProof_8, Matrix.one_mul]
  have hz : ∀ γ δ : Γ, γ * δ = 1 → R.ρ (X.π γ) * R.ρ (X.π δ) = 1 := fun γ δ e => by
    rw [← map_mul, ← map_mul, e, map_one, map_one]
  have hρ : ∀ γ : Γ, B' * ψ * (cardIdentity_2 (R.ρ (X.π γ)) * (B' * ψ)) = cardIdentity_2 (R.ρ (X.π γ)) * (B' * ψ) := fun γ => by
    obtain ⟨C, h1, -⟩ := hC _ _ (hz γ γ⁻¹ (mul_inv_cancel γ)) fun b hb => ⟨hst γ b hb, hst γ⁻¹ b hb⟩
    have h2 := congrArg (fun A => A.map (Int.castRingHom ℝ)) h1
    simp only [Matrix.map_mul] at h2
    rw [← Matrix.mul_assoc (cardIdentity_2 _), show cardIdentity_2 (R.ρ (X.π γ)) * B' = B' * cardIdentity_2 C from h2, Matrix.mul_assoc B' (cardIdentity_2 C) ψ, hfix]
  refine ⟨B' * ψ, hfix _ ψ, fun y => ?_, hsy, fun γ => ?_⟩
  · rw [hspImpl]
    refine ⟨fun hy => ⟨ψ *ᵥ y, (mulVec_mulVec _ _ _).trans hy⟩, ?_⟩
    rintro ⟨c, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, logHeightInProof_8, Matrix.mul_one]
  · have h1 := (hsy q0 hq0Impl).eq
    have h2 := (hsy _ (hc.intermediateFieldAlgebraicNumbers γ.1 γ.2 q0 hq0Impl)).eq
    have h3 := R.pos _ (X.analyticAtGtPolynomial _ (hc.intermediateFieldAlgebraicNumbers γ.1 γ.2 q0 hq0Impl)).2
    have h4 : (cardIdentity_2 _)ᵀ * _ * cardIdentity_2 _ = _ := R.inv (X.π γ) _ (X.analyticAtGtPolynomial _ hq0Impl).2
    have h5 : cardIdentity_2 (R.ρ (X.π γ)) * cardIdentity_2 (R.ρ (X.π γ⁻¹)) = 1 := by
      have := congrArg (fun A => A.map (Int.castRingHom ℝ)) (hz γ γ⁻¹ (mul_inv_cancel γ))
      simp only [Matrix.map_mul] at this
      exact this.trans (Matrix.map_one _ (map_zero _) (map_one _))
    have h6Impl := congrArg transpose (hρ γ⁻¹)
    have h7 := congrArg transpose h5
    have h8Impl := hfix _ ψ
    rw [← X.zMod_5 γ q0 hq0Impl] at h4
    rw [transpose_mul, show (matrixMvPolynomial_6 R.Hp _)ᵀ = _ from (R.pos _ (X.analyticAtGtPolynomial _ hq0Impl).2).1.eq] at h1
    rw [transpose_mul, show (matrixMvPolynomial_6 R.Hp _)ᵀ = _ from h3.1.eq] at h2
    rw [← hρ γ]
    refine (((isUnit_iff_isUnit_det _).2 h3.det_pos.ne'.isUnit).mul_right_inj).1 ?_
    simp only [inrIdentity] at h2 ⊢
    generalize B' * ψ = P, cardIdentity_2 (R.ρ (X.π γ)) = ρ, cardIdentity_2 (R.ρ (X.π γ⁻¹)) = σ, matrixMvPolynomial_6 R.Hp (castAddNatAdd (X.pr q0.2.1)) = H,
      matrixMvPolynomial_6 R.Hp (castAddNatAdd (X.pr (submoduleInProof_13 γ.1 q0.2.1))) = H' at *
    simp only [transpose_mul, transpose_one] at h6Impl h7
    have h9Impl : H' * (P * ρ) = Pᵀ * σᵀ * (H * P) := by
      rw [← h1, ← Matrix.mul_assoc _ Pᵀ, h6Impl, ← h4, ← Matrix.mul_assoc, ← h2]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc σᵀ, h7, Matrix.one_mul]
    rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc H' _ P, h9Impl]
    simp only [Matrix.mul_assoc, h8Impl]

def matrixInProof_810 (R m n : Type) [CommRing R] : Matrix m n R ≃ₗ[R] (m × n → R) where
  toFun x i := x i.1 i.2
  invFun y := of fun i j => y (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem blockDiagonalEqMatrix {R m n : Type} [CommRing R] [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m m R)
    (x : Matrix m n R) : (blockDiagonal fun _ : n => A) *ᵥ matrixInProof_810 R m n x = matrixInProof_810 R m n (A * x) := by
  funext y
  show ∑ z, _ = ∑ j, _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

theorem hconnAddBound : StabSubringCondition_6 := by
  intro hvImpl ht ssImpl G g r d e _ _ h S Γ hc hconn X K hK
  obtain ⟨⟨R, r1, -, addBound⟩, -⟩ := hvImpl g
  obtain ⟨Z, z1Impl, -, powMemAddSubmonoid⟩ := (ht g _ (Fin r) R).2
  have hZImpl : ∀ (k : Type) [CommRing k] γ, (Z.ρ γ).map (Int.cast : ℤ → k) = blockDiagonal fun _ => castMatrix k γ :=
    fun k _ γ => by rw [z1Impl, r1, blockDiagonal_map _ _ Int.cast_zero]; rfl
  obtain ⟨P, p1, p2, p3Impl, primrecGtPair⟩ := ssImpl G d e h S Γ hc hconn g X.toPderivGtCondition _ Z (K.map (matrixInProof_810 ℚ _ _).toLinearMap) (by
    rintro γ _ ⟨x, hx, rfl⟩
    exact ⟨_, hK γ x hx, by rw [hZImpl]; exact (blockDiagonalEqMatrix _ _).symm⟩)
  have hm : ∀ x, P *ᵥ matrixInProof_810 ℝ _ _ x = matrixInProof_810 ℝ _ _ x ↔ x ∈ submoduleMatrix_6 ℝ K := fun x => by
    rw [p2, Submodule.map_coe, Set.image_image, submoduleMatrix_6, ← Submodule.apply_mem_span_image_iff_mem_span
      (f := (matrixInProof_810 ℝ _ _).toLinearMap) (matrixInProof_810 ℝ _ _).injective, Set.image_image]
    rfl
  have hn : ∀ (H : matrixSymplecticGroup g ℝ) (x y : subringInProof_9 g r ℝ),
      traceMvPolynomial H x y = matrixInProof_810 ℝ _ _ x ⬝ᵥ (blockDiagonal fun _ => H) *ᵥ matrixInProof_810 ℝ _ _ y := fun H x y => by
    rw [blockDiagonalEqMatrix, traceMvPolynomial, Matrix.mul_assoc, dotProduct, Fintype.sum_prod_type_right]
    rfl
  let T := (matrixInProof_810 ℝ (nonUnitalSubalgebra g) (Fin r)).symm.toLinearMap ∘ₗ P.mulVecLin ∘ₗ (matrixInProof_810 ℝ (nonUnitalSubalgebra g) (Fin r)).toLinearMap
  have hT : ∀ x, matrixInProof_810 ℝ _ _ (T x) = P *ᵥ matrixInProof_810 ℝ _ _ x := fun _ => rfl
  refine ⟨T, fun x => (hm _).1 (by rw [hT, mulVec_mulVec, p1]),
    fun x hx => (matrixInProof_810 ℝ _ _).injective ((hT x).trans ((hm x).2 hx)), fun γ x => (matrixInProof_810 ℝ _ _).injective ?_,
    fun p hp x y => ?_⟩
  · rw [hT, ← blockDiagonalEqMatrix, ← blockDiagonalEqMatrix, hT, mulVec_mulVec, mulVec_mulVec, ← hZImpl]
    exact congrArg (· *ᵥ _) (primrecGtPair γ)
  · have h1 := (p3Impl p hp).eq
    rw [transpose_mul, show (matrixMvPolynomial_6 Z.Hp _)ᵀ = _ from (Z.pos _ (X.analyticAtGtPolynomial p hp).2).1.eq, powMemAddSubmonoid, addBound] at h1
    rw [hn, hn, hT, hT, mulVec_mulVec, ← h1, ← mulVec_mulVec, dotProduct_mulVec _ Pᵀ, vecMul_transpose]

end OptimalSubvarieties.UniformizingMaps
