import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Set

namespace OptimalSubvarieties.AnalyticOnNhdSumAnalyticOnNhdProdTheory

theorem isOpenInclusion {κ Y : Type} [Fintype κ] [TopologicalSpace Y] {D : Set (κ → ℂ)} (hD : IsOpen D)
    {β : (κ → ℂ) → Y} (hβ : ContinuousOn β D) {M : Set Y} (hM : ∀ w ∈ D, β w ∈ M) {𝒳 : Set (Set Y)}
    (hc : 𝒳.Countable) (hclImpl : ∀ X ∈ 𝒳, ∀ y ∈ M, y ∈ closure X → y ∈ X) {w : κ → ℂ} (hw : w ∈ D)
    (hg : ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) :
    ∃ X ∈ 𝒳, ∃ V : Set (κ → ℂ), IsOpen V ∧ V.Nonempty ∧ V ⊆ D ∧ ∀ v ∈ V, β v ∈ X := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hg.and (hD.mem_nhds hw))
  set B := closedBall w (ε / 2) with hB
  have hBD : B ⊆ D := fun x hx => (hb x (lt_of_le_of_lt (mem_closedBall.1 hx) (by linarith))).2
  have hBUImpl : ∀ x ∈ B, β x ∈ ⋃₀ 𝒳 := fun x hx => (hb x (lt_of_le_of_lt (mem_closedBall.1 hx) (by linarith))).1
  haveI : Countable 𝒳 := hc.to_subtype
  let f : Option 𝒳 → Set (κ → ℂ) := fun o => o.elim (ball w (ε / 2))ᶜ fun X => B ∩ β ⁻¹' closure (X : Set Y)
  have hfc : ∀ o, IsClosed (f o) := by
    rintro (_ | X)
    · exact isOpen_ball.isClosed_compl
    · exact (hβ.mono hBD).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_closure
  have hfu : ⋃ o, f o = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ ball w (ε / 2)
    · have hxB : x ∈ B := ball_subset_closedBall hx
      obtain ⟨X, hX, hAddLeX⟩ := hBUImpl x hxB
      exact mem_iUnion.2 ⟨some ⟨X, hX⟩, hxB, subset_closure hAddLeX⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  have hdenseImpl := dense_iUnion_interior_of_closed hfc hfu
  obtain ⟨p, hp1, hp2⟩ := hdenseImpl.inter_open_nonempty (ball w (ε / 2)) isOpen_ball
    ⟨w, mem_ball_self (by linarith)⟩
  obtain ⟨o, hpo⟩ := mem_iUnion.1 hp2
  cases o with
  | none =>
    exfalso
    have := interior_subset hpo
    exact this hp1
  | some X =>
    refine ⟨X, X.2, interior (f (some X)) ∩ ball w (ε / 2), isOpen_interior.inter isOpen_ball, ⟨p, hpo, hp1⟩,
      fun v hvImpl => hBD (ball_subset_closedBall hvImpl.2), fun v hvImpl => ?_⟩
    have k := interior_subset hvImpl.1
    exact hclImpl X X.2 (β v) (hM v (hBD k.1)) k.2

theorem xMembership_26 {κ Y : Type} [Fintype κ] [TopologicalSpace Y] {D : Set (κ → ℂ)} (hD : IsOpen D)
    (hDrestrict : IsPreconnected D) {β : (κ → ℂ) → Y} {X : Set Y} {V : Set (κ → ℂ)} (hV : IsOpen V) (hVn : V.Nonempty)
    (hVD : V ⊆ D) (hEqInProof_39 : ∀ v ∈ V, β v ∈ X)
    (hloc : ∀ w ∈ D, w ∈ closure {u | ∀ᶠ u' in 𝓝 u, β u' ∈ X} → ∀ᶠ u' in 𝓝 w, β u' ∈ X) :
    ∀ w ∈ D, β w ∈ X := by
  set E := {u | ∀ᶠ u' in 𝓝 u, β u' ∈ X} with hE
  have hPowIdentity_19 : IsOpen E := isOpen_setOf_eventually_nhds
  have hzInProof : V ⊆ E := fun v hvImpl => Filter.mem_of_superset (hV.mem_nhds hvImpl) fun u hu => hEqInProof_39 u hu
  obtain ⟨v, hvImpl⟩ := hVn
  have hsub : D ⊆ E := hDrestrict.subset_of_closure_inter_subset hPowIdentity_19 ⟨v, hVD hvImpl, hzInProof hvImpl⟩
    (fun w ⟨hw1, hw2Impl⟩ => hloc w hw2Impl hw1)
  intro w hw
  exact (hsub hw).self_of_nhds

theorem analyticAtGtSum {κ ι : Type} [Fintype κ] {s : Set (κ → ℂ)} (u : Finset ι) (f : ι → (κ → ℂ) → ℂ)
    (h : ∀ i ∈ u, AnalyticOnNhd ℂ (f i) s) : AnalyticOnNhd ℂ (fun t => ∑ i ∈ u, f i t) s := by
  have e : (fun t => ∑ i ∈ u, f i t) = ∑ i ∈ u, f i := by
    funext t
    simp [Finset.sum_apply]
  rw [e]
  exact Finset.analyticOnNhd_sum u h

theorem analyticOnNhdGtProd {κ ι : Type} [Fintype κ] {s : Set (κ → ℂ)} (u : Finset ι) (f : ι → (κ → ℂ) → ℂ)
    (h : ∀ i ∈ u, AnalyticOnNhd ℂ (f i) s) : AnalyticOnNhd ℂ (fun t => ∏ i ∈ u, f i t) s := by
  have e : (fun t => ∏ i ∈ u, f i t) = ∏ i ∈ u, f i := by
    funext t
    simp [Finset.prod_apply]
  rw [e]
  exact Finset.analyticOnNhd_prod u h

theorem analyticAtGtDet_4 {κ : Type} [Fintype κ] {n : ℕ} {s : Set (κ → ℂ)} (M : (κ → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, AnalyticOnNhd ℂ (fun t => M t i j) s) : AnalyticOnNhd ℂ (fun t => (M t).det) s := by
  simp only [Matrix.det_apply]
  have : ∀ σ : Equiv.Perm (Fin n), AnalyticOnNhd ℂ (fun t => Equiv.Perm.sign σ • ∏ i, M t (σ i) i) s := by
    intro σ
    simp only [Units.smul_def, zsmul_eq_mul]
    exact analyticOnNhd_const.mul (analyticOnNhdGtProd _ (fun i t => M t (σ i) i) fun i _ => h (σ i) i)
  exact analyticAtGtSum _ (fun σ t => Equiv.Perm.sign σ • ∏ i, M t (σ i) i) fun σ _ => this σ

theorem analyticOnNhdGt_10 {κ : Type} [Fintype κ] {n : ℕ} {s : Set (κ → ℂ)} (M : (κ → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, AnalyticOnNhd ℂ (fun t => M t i j) s) (hd : ∀ t ∈ s, (M t).det ≠ 0) :
    ∀ i j, AnalyticOnNhd ℂ (fun t => (M t)⁻¹ i j) s := by
  intro i j
  have e : ∀ t, (M t)⁻¹ i j = ((M t).det)⁻¹ * (M t).adjugate i j := fun t => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  simp only [e]
  refine ((analyticAtGtDet_4 M h).inv hd).mul ?_
  simp only [Matrix.adjugate_apply]
  apply analyticAtGtDet_4
  intro a b
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact analyticOnNhd_const
  · exact h a b

theorem analyticOnNhdGtMul {κ : Type} [Fintype κ] {n : ℕ} {s : Set (κ → ℂ)} {l m : Type} [Fintype m]
    (A : (κ → ℂ) → Matrix l m ℂ) (B : (κ → ℂ) → Matrix m (Fin n) ℂ)
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun t => A t i j) s) (hB : ∀ i j, AnalyticOnNhd ℂ (fun t => B t i j) s) :
    ∀ i j, AnalyticOnNhd ℂ (fun t => (A t * B t) i j) s := by
  intro i j
  simp only [Matrix.mul_apply]
  exact analyticAtGtSum _ (fun k t => A t i k * B t k j) fun k _ => (hA i k).mul (hB k j)

theorem analyticAtGt_3 {κ : Type} [Fintype κ] {n : ℕ} {s : Set (κ → ℂ)} (M : (κ → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, AnalyticOnNhd ℂ (fun t => M t i j) s) (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun t => φ (M t)) s := by
  have e : ∀ t, φ (M t) = ∑ i, ∑ j, M t i j * φ (Matrix.single i j 1) := by
    intro t
    conv_lhs => rw [Matrix.matrix_eq_sum_single (M t)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [e]
  exact analyticAtGtSum _ (fun i t => ∑ j, M t i j * φ (Matrix.single i j 1)) fun i _ =>
    analyticAtGtSum _ (fun j t => M t i j * φ (Matrix.single i j 1)) fun j _ => (h i j).mul analyticOnNhd_const

local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B

theorem matrixFrameMem {κ : Type} [Fintype κ] {G m : ℕ} {D : Set (κ → ℂ)} (hD : IsOpen D)
    {β : (κ → ℂ) → Matrix (Fin G) (Fin G) ℂ} (hβ : ∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) D)
    (frameInProof : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (hLinearIndependentGt : frameInProof.det ≠ 0)
    {D' : Set (Fin m → ℂ)} (hD' : IsOpen D') (h0 : (0 : Fin m → ℂ) ∈ D')
    (Φ : (Fin m → ℂ) → Matrix (Fin G) (Fin G) ℂ) (Ξ : Fin m → Matrix (Fin G) (Fin G) ℂ)
    (powerSeriesCoeff_13 : LinearIndependent ℂ Ξ)
    (logHeightLeNum : ∀ c ∈ D', ∃ k : Matrix (Fin G) (Fin G) ℂ, k.det ≠ 0 ∧
      Matrix.fromRows (Φ c) 1 ⬝ₘ k = frameInProof ⬝ₘ Matrix.fromRows 1 (∑ i, c i • Ξ i))
    {w : κ → ℂ} (hw : w ∈ D) (mvPowerSeriesConstantCoeff_4 : Φ 0 = β w)
    (hacc : w ∈ closure {u | ∀ᶠ u' in 𝓝 u, β u' ∈ Φ '' D'}) :
    ∀ᶠ u in 𝓝 w, β u ∈ Φ '' D' := by
  classical
  set F : (κ → ℂ) → Matrix (Fin G ⊕ Fin G) (Fin G) ℂ := fun u => frameInProof⁻¹ ⬝ₘ Matrix.fromRows (β u) 1 with hF
  set P : (κ → ℂ) → Matrix (Fin G) (Fin G) ℂ := fun u => (F u).toRows₁ with hP
  set Q : (κ → ℂ) → Matrix (Fin G) (Fin G) ℂ := fun u => (F u).toRows₂ with hQ
  have hIsUnitEqIsUnitIffNeZero_2 : IsUnit frameInProof.det := isUnit_iff_ne_zero.2 hLinearIndependentGt
  have hMatrixIdentity_148 : ∀ u, F u = Matrix.fromRows (P u) (Q u) := fun u => (Matrix.fromRows_toRows (F u)).symm
  have key : ∀ u (A k M : Matrix (Fin G) (Fin G) ℂ), β u = A →
      Matrix.fromRows A 1 ⬝ₘ k = frameInProof ⬝ₘ Matrix.fromRows 1 M → P u * k = 1 ∧ Q u * k = M := by
    intro u A k M hA e
    have e2 : F u ⬝ₘ k = Matrix.fromRows 1 M := by
      have e4 : F u ⬝ₘ k = frameInProof⁻¹ ⬝ₘ (Matrix.fromRows A 1 ⬝ₘ k) := by
        simp only [hF]
        rw [hA]
        exact Matrix.mul_assoc _ _ _
      rw [e4, e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hIsUnitEqIsUnitIffNeZero_2, Matrix.one_mul]
    rw [hMatrixIdentity_148, Matrix.fromRows_mul] at e2
    exact ⟨by simpa using congrArg Matrix.toRows₁ e2, by simpa using congrArg Matrix.toRows₂ e2⟩
  obtain ⟨mvPolynomialInProof, -, hk0Impl⟩ := logHeightLeNum 0 h0
  have hMatrixIdentity_3 : Matrix.fromRows (Φ 0) 1 ⬝ₘ mvPolynomialInProof = frameInProof ⬝ₘ Matrix.fromRows 1 0 := by simpa using hk0Impl
  obtain ⟨hMvPolynomialEqZero_2, hAevalEqZero_2⟩ := key w (Φ 0) mvPolynomialInProof 0 mvPowerSeriesConstantCoeff_4.symm hMatrixIdentity_3
  have hDetDistinct_17 : (P w).det ≠ 0 := by
    have := congrArg Matrix.det hMvPolynomialEqZero_2
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  have hFa : ∀ i j, AnalyticOnNhd ℂ (fun u => F u i j) D := by
    intro i j
    simp only [hF, Matrix.mul_apply]
    refine analyticAtGtSum _ (fun k u => frameInProof⁻¹ i k * Matrix.fromRows (β u) 1 k j) fun k _ => analyticOnNhd_const.mul ?_
    cases k with
    | inl k => simpa using hβ k j
    | inr k => simp only [Matrix.fromRows_apply_inr]; exact analyticOnNhd_const
  have hPa : ∀ i j, AnalyticOnNhd ℂ (fun u => P u i j) D := fun i j => hFa (Sum.inl i) j
  have hQa : ∀ i j, AnalyticOnNhd ℂ (fun u => Q u i j) D := fun i j => hFa (Sum.inr i) j
  have hContinuousAtIdentity_11 : ContinuousAt (fun u => (P u).det) w := (analyticAtGtDet_4 P hPa w hw).continuousAt
  obtain ⟨δ, hδ, hBD, hMatrixIdentity_12⟩ : ∃ δ > 0, Metric.ball w δ ⊆ D ∧ ∀ u ∈ Metric.ball w δ, (P u).det ≠ 0 := by
    have h1 : ∀ᶠ u in 𝓝 w, (P u).det ≠ 0 := hContinuousAtIdentity_11.eventually_ne hDetDistinct_17
    have h2 : ∀ᶠ u in 𝓝 w, u ∈ D := hD.mem_nhds hw
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
    exact ⟨δ, hδ, fun u hu => (hb u hu).2, fun u hu => (hb u hu).1⟩
  set B := Metric.ball w δ with hB
  have hMulEqMatrix_3 : ∀ i j, AnalyticOnNhd ℂ (fun u => (P u)⁻¹ i j) B :=
    analyticOnNhdGt_10 P (fun i j => (hPa i j).mono hBD) hMatrixIdentity_12
  set subalgebraInProof_8 : (κ → ℂ) → Matrix (Fin G) (Fin G) ℂ := fun u => Q u * (P u)⁻¹ with monicInProof_33
  have hPolynomialEqZero_2 : ∀ i j, AnalyticOnNhd ℂ (fun u => subalgebraInProof_8 u i j) B :=
    analyticOnNhdGtMul Q (fun u => (P u)⁻¹) (fun i j => (hQa i j).mono hBD) hMulEqMatrix_3
  set L : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin G) (Fin G) ℂ := Fintype.linearCombination ℂ Ξ with hDifferentiableOnStrictBound
  have hL : ∀ c, L c = ∑ i, c i • Ξ i := fun c => Fintype.linearCombination_apply ℂ Ξ c
  have hInjectiveEqBy_4 : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    rw [hL] at hc
    funext i
    exact Fintype.linearIndependent_iff.1 powerSeriesCoeff_13 c hc i
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective L hInjectiveEqBy_4
  have hSpanEqBy : ∀ c, π (L c) = c := fun c => by simpa using LinearMap.congr_fun hπ c
  have mem : ∀ u ∈ B, β u ∈ Φ '' D' → L (π (subalgebraInProof_8 u)) = subalgebraInProof_8 u := by
    rintro u - ⟨c, hc, coeffInProof_58⟩
    obtain ⟨k, -, hk⟩ := logHeightLeNum c hc
    obtain ⟨h1, h2⟩ := key u (Φ c) k (∑ i, c i • Ξ i) coeffInProof_58.symm hk
    have hk' : (P u)⁻¹ = k := Matrix.inv_eq_right_inv h1
    have e : subalgebraInProof_8 u = L c := by
      simp only [monicInProof_33]
      rw [hk', h2, hL]
    rw [e, hSpanEqBy]
  obtain ⟨z0, hFromRows_2, hFromRows⟩ : (B ∩ {u | ∀ᶠ u' in 𝓝 u, β u' ∈ Φ '' D'}).Nonempty :=
    mem_closure_iff.1 hacc B Metric.isOpen_ball (Metric.mem_ball_self hδ)
  have hH : ∀ u ∈ B, L (π (subalgebraInProof_8 u)) = subalgebraInProof_8 u := by
    intro u hu
    ext i j
    let φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M => (M - L (π M)) i j
        map_add' := by intro x y; simp only [map_add, Matrix.sub_apply, Matrix.add_apply]; ring
        map_smul' := by intro c x; simp only [map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
    have han : AnalyticOnNhd ℂ (fun u => φ (subalgebraInProof_8 u)) B := analyticAtGt_3 subalgebraInProof_8 hPolynomialEqZero_2 φ
    have hzeroImpl : (fun u => φ (subalgebraInProof_8 u)) =ᶠ[𝓝 z0] 0 := by
      have h2 : ∀ᶠ u in 𝓝 z0, u ∈ B := Metric.isOpen_ball.mem_nhds hFromRows_2
      filter_upwards [hFromRows, h2] with u hu1 hu2
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mem u hu2 hu1, sub_self, Matrix.zero_apply]
    have k := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball w δ).isPreconnected hFromRows_2 hzeroImpl hu
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Matrix.sub_apply] at k
    exact (sub_eq_zero.1 k).symm
  set cf : (κ → ℂ) → (Fin m → ℂ) := fun u => π (subalgebraInProof_8 u) with hcf
  have submoduleInProof_679 : subalgebraInProof_8 w = 0 := by
    simp only [monicInProof_33]
    rw [Matrix.inv_eq_right_inv hMvPolynomialEqZero_2, hAevalEqZero_2]
  have algebraMapInProof_149 : cf w = 0 := by simp only [hcf, submoduleInProof_679, map_zero]
  have hCoeffMemSubring : ContinuousAt subalgebraInProof_8 w :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hPolynomialEqZero_2 i j w (Metric.mem_ball_self hδ)).continuousAt
  have hcc : ContinuousAt cf w := (LinearMap.continuous_of_finiteDimensional π).continuousAt.comp hCoeffMemSubring
  have logHeightLeFinrank : ∀ᶠ u in 𝓝 w, cf u ∈ D' := hcc.preimage_mem_nhds (by rw [algebraMapInProof_149]; exact hD'.mem_nhds h0)
  filter_upwards [logHeightLeFinrank, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with u hu1 hu2
  refine ⟨cf u, hu1, ?_⟩
  obtain ⟨k', -, hk'⟩ := logHeightLeNum (cf u) hu1
  have e1 : ∑ i, cf u i • Ξ i = subalgebraInProof_8 u := by rw [← hL]; exact hH u hu2
  rw [e1] at hk'
  have hAsIdealIff : IsUnit (P u).det := isUnit_iff_ne_zero.2 (hMatrixIdentity_12 u hu2)
  have e3Impl : Matrix.fromRows 1 (subalgebraInProof_8 u) = F u ⬝ₘ (P u)⁻¹ := by
    rw [hMatrixIdentity_148, Matrix.fromRows_mul, Matrix.mul_nonsing_inv _ hAsIdealIff]
  have e2 : frameInProof ⬝ₘ Matrix.fromRows 1 (subalgebraInProof_8 u) = Matrix.fromRows (β u) 1 ⬝ₘ (P u)⁻¹ := by
    rw [e3Impl]
    have e5 : F u ⬝ₘ (P u)⁻¹ = frameInProof⁻¹ ⬝ₘ (Matrix.fromRows (β u) 1 ⬝ₘ (P u)⁻¹) := by
      simp only [hF]
      exact Matrix.mul_assoc _ _ _
    rw [e5, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hIsUnitEqIsUnitIffNeZero_2, Matrix.one_mul]
  rw [e2] at hk'
  have b2Impl : k' = (P u)⁻¹ := by simpa using congrArg Matrix.toRows₂ hk'
  have b1Impl : Φ (cf u) * k' = β u * (P u)⁻¹ := by simpa using congrArg Matrix.toRows₁ hk'
  rw [b2Impl] at b1Impl
  have := congrArg (· * P u) b1Impl
  simpa [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAsIdealIff] using this

end OptimalSubvarieties.AnalyticOnNhdSumAnalyticOnNhdProdTheory
