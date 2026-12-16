import Mathlib.Data.Rat.Star
import P.ExplicitAbelianVarieties.TorsionGaloisAction.MulIdentity
import P.ExplicitAbelianVarieties.TorsionGaloisAction.PosRangeIdentityDecAltData

section
open ExplicitBounds.RingAutContinuousTheory
namespace ExplicitBounds.ThetaFunctions.PermEquivPermPhaseData

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω Ω' H N : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
  {G : AddSubgroup ((Fin g → ℂ) × FinInProof (Fin g))} {ϑ : (Fin g → ℂ) → FactorialCarrier (Fin g) 4 → ℂ}

noncomputable def linearMapBilinForm_5 (H : Matrix (Fin g) (Fin g) ℂ) :
    LinearMap.BilinForm ℝ (Fin g → ℂ) :=
  LinearMap.mk₂ ℝ (fun a b => (starInProof_2 H a b).im) (fun _ _ _ => by
    simp [starInProof_2, mulVec_add])
    (fun _ _ _ => by simp [starInProof_2, mulVec_smul]) (fun _ _ _ => by
      simp [starInProof_2]) fun _ _ _ => by simp [starInProof_2]

theorem posDefEqN_2 (h : MatrixRingAutAddSubgroupQuotientData Ω σ Λ (addSubgroupInProof_14 g) G)
    (t : AddSubgroupMatrixWIdentitySuccData Λ H ϑ)
    (k : ∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (subalgebraOpens_2 4 Ω a b)) = c • ϑ z) :
    H.PosDef ∧ ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, linearMapBilinForm_5 H l l' = n := by
  obtain ⟨c₀, h₀⟩ := k 0 0 (zero_mem _)
  have x0 : c₀ • ϑ 0 ≠ 0 := fun e => (subalgebraOpens_15 h.sg).ne 0 (funext fun b => by
    simpa using congrFun (h₀.trans e) b)
  obtain ⟨a1, a2, a3⟩ := t.addIdentity_120 h.weierstrassPIdentity fun e => x0 (by simp [e])
  refine ⟨a1.posDef_iff_isUnit.2 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero H.mulVecLin).2 fun v hvImpl => ?_)), a2⟩
  obtain ⟨L, l1, l2Impl⟩ := addSubgroupIff_6 h.sg
  have m : ∀ r : ℝ, r • v ∈ Λ := fun r => by
    obtain ⟨a, ha⟩ := h.left (r • v)
    obtain ⟨c, hc⟩ := k _ _ ha
    rw [← zero_add (r • v), a3 _ (by rw [mulVec_smul, show H *ᵥ v = 0 from hvImpl, smul_zero]),
      ← inv_smul_smul₀ (left_ne_zero_of_smul x0) (ϑ 0), ← h₀, smul_smul] at hc
    have e : subalgebraOpens_2 4 Ω a = σ.symm (c * c₀⁻¹) • subalgebraOpens_2 4 Ω 0 :=
      funext fun b => σ.injective (by
      simpa using congrFun hc b)
    rw [h.sg.subalgebraOpensEqExp,
      h.sg.subalgebraOpensEqExp, smul_smul,
      ← eq_inv_smul_iff₀ (expNeZero _), smul_smul] at e
    have := (l2Impl.inj _ _).1 ⟨_, e⟩
    rw [show explicitBounds_3 Ω 0 = 0 by
      ext; simp [explicitBounds_3, explicitBounds_5, mulVec, dotProduct], sub_zero, l1, ← h.snd] at this
    simpa [h.fst] using sub_mem ha this
  have := h.weierstrassPIdentity.1
  simpa using PreconnectedSpace.constant (f := fun r : ℝ => (⟨r • v, m r⟩ : Λ)) inferInstance
    (by fun_prop) (x := 1) (y := 0)

theorem xIdentity_92 {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : n ≠ 0)
    (x : E) :
    n • (n : ℝ)⁻¹ • x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

theorem addSubgroupEqAdd_2 (h : MatrixRingAutAddSubgroupQuotientData Ω σ Λ (addSubgroupInProof_14 g) G) {n : ℕ}
    (hn : n ≠ 0) {U : FinInProof (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, n • a ∈ addSubgroupInProof_14 g → (U a, a) ∈ G) : (∀ l ∈ addSubgroupInProof_14 g, U l ∈ Λ) ∧
      ∀ x ∈ Λ, ∃ l ∈ addSubgroupInProof_14 g, ∃ y ∈ Λ, x = U l + n • y := by
  refine ⟨fun l hl => by simpa [h.fst] using sub_mem (k l (nsmul_mem hl n)) ((h.snd l).2 hl),
    fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := h.left ((n : ℝ)⁻¹ • x)
  have b : n • a ∈ addSubgroupInProof_14 g := by
    simpa [xIdentity_92 hn, h.snd] using sub_mem (nsmul_mem ha n) ((h.fst x).2 hx)
  refine ⟨_, b, _, by simpa [h.fst] using sub_mem ha (k a b), ?_⟩
  rw [smul_sub, xIdentity_92 hn, map_nsmul, add_sub_cancel]

theorem explicitBoundsEqK {l l' : FinInProof (Fin g)} (h : l ∈ addSubgroupInProof_14 g)
    (h' : l' ∈ addSubgroupInProof_14 g) : ∃ k : ℤ, explicitBounds l l' = k := by
  obtain ⟨l, rfl⟩ := addSubgroupIff_12.1 h
  obtain ⟨l', rfl⟩ := addSubgroupIff_12.1 h'
  exact ⟨_, subIdentity_5 _ _⟩

theorem expIff_10 {t : ℝ} : expInProof_3 (2 * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [expInProof_3, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun e => ?_, fun e => by rw [e]; push_cast; ring⟩
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
    (show _ * (t : ℂ) = _ * (k : ℂ) by linear_combination e)

theorem mulIff_63 {p : ℕ} (hp : p ≠ 0) {U : FinInProof (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, (16 * p) • a ∈ addSubgroupInProof_14 g → ∀ b, (16 * p) • b ∈ addSubgroupInProof_14 g →
      σ (expInProof_3 (16 * explicitBounds a b)) = expInProof_3 (linearMapBilinForm_5 H (U a) (U b))) {l l'}
        (h : l ∈ addSubgroupInProof_14 g) (h' : l' ∈ addSubgroupInProof_14 g) :
    (∃ k : ℤ, explicitBounds l l' = p * k) ↔ ∃ k : ℤ,
      linearMapBilinForm_5 H (U l) (U l') = 16 * (p * k) := by
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have := k (((2 * p : ℕ) : ℝ)⁻¹ • l) (by
    rw [show 16 * p = 8 * (2 * p) by ring, mul_smul, xIdentity_92 (by omega)]
    exact nsmul_mem h _) (((4 : ℕ) : ℝ)⁻¹ • l') (by
    rw [show 16 * p = 4 * p * 4 by ring, mul_smul, xIdentity_92 (by omega)]
    exact nsmul_mem h' _)
  simp only [map_smul, LinearMap.smul_apply, explicitBoundsIdentity, explicitBoundsIdentity_2,
    smul_eq_mul] at this
  replace this :
    σ (expInProof_3 (2 * (explicitBounds l l' / p : ℝ))) = expInProof_3
    (2 * (linearMapBilinForm_5 H (U l) (U l') / (16 * p) : ℝ)) := by
    convert this using 2
    · congr 1
      push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  have e := expIff_10.symm.trans
    (((EmbeddingLike.map_eq_one_iff (f := σ)).symm.trans
    (by rw [this])).trans expIff_10)
  simp only [div_eq_iff p0, div_eq_iff (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) p0)] at e
  simpa only [mul_comm, mul_left_comm, mul_assoc] using e

theorem lIdentity_18 {p : ℕ} {l : FinInProof (Fin g)} (h : l ∈ addSubgroupInProof_14 g)
    (k : ∀ l' ∈ addSubgroupInProof_14 g, ∃ k : ℤ, explicitBounds l l' = p * k) :
      ∃ l' ∈ addSubgroupInProof_14 g, l = p • l' := by
  obtain ⟨x, rfl⟩ := addSubgroupIff_12.1 h
  choose a ha using fun i => k _ (addSubgroupIff_12.2 ⟨(0, Pi.single i 1), rfl⟩)
  choose b hb using fun i => k _ (addSubgroupIff_12.2 ⟨(-Pi.single i 1, 0), rfl⟩)
  simp only [subIdentity_5] at ha hb
  refine ⟨_, addSubgroupIff_12.2 ⟨(a, b), rfl⟩, Prod.ext (funext fun i => ?_) (funext fun i =>
    ?_)⟩
  · simpa [explicitBounds_2] using ha i
  · simpa [explicitBounds_2] using hb i

theorem expGt_30 (s : IsSymmPosDefCondition Ω) (h : H.IsHermitian)
    (k : ∀ a b, linearMapBilinForm_5 H (N *ᵥ explicitBounds_3 Ω a) (N *ᵥ explicitBounds_3 Ω b) = 16 * explicitBounds
      a b) {f : (Fin g → ℂ) → ℂ}
    (d : Differentiable ℂ f) : DifferentiableExpCondition Ω 1 fun a => Complex.exp (-(Real.pi / 2) *
      starInProof_2 H (N *ᵥ explicitBounds_3 Ω ((4⁻¹ : ℝ) • a)) (N *ᵥ explicitBounds_3 Ω ((4⁻¹ : ℝ) • a))) *
        f (N *ᵥ explicitBounds_3 Ω ((4⁻¹ : ℝ) • a)) := by
  have e : ∀ z y, starInProof_2 (Nᴴ * H * N) z y = starInProof_2 H (N *ᵥ z) (N *ᵥ y) :=
    fun z y => by
    simp only [starInProof_2, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  obtain ⟨q, q1Impl, q2Impl⟩ :=
    differentiableEqStar s (isHermitian_conjTranspose_mul_mul N h) fun a b =>
    e _ _ ▸ k a b
  obtain ⟨P, hP⟩ := s.existsToFunMapAdd
  have n : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z :=
    N.mulVecLin.toContinuousLinearMap.differentiable
  refine ⟨fun z => Complex.exp (-(Real.pi / 2) * q ((4⁻¹ : ℝ) • z)) * f (N *ᵥ (4⁻¹ : ℝ) • z),
    by fun_prop, fun a => ?_⟩
  have e1 : explicitBounds_3 Ω ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℝ) • explicitBounds_3 Ω a := hP ▸ map_smul P _ _
  have e2 : explicitBounds_5 ((4⁻¹ : ℝ) • a).1 = (4⁻¹ : ℝ) • explicitBounds_5 a.1 := by
    ext; simp [explicitBounds_5]
  simp only [← e1, q2Impl, e, expInProof_3, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [e2, e1, smul_dotProduct, dotProduct_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem expIdentity_277 (h : H.IsHermitian) {z l : Fin g → ℂ} :
    Complex.exp (-(Real.pi / 2) * starInProof_2 H (z + l) (z + l)) *
      Complex.exp (Real.pi * (starInProof_2 H z l + starInProof_2 H l l / 2)) =
    expInProof_3 (linearMapBilinForm_5 H z l) * Complex.exp (-(Real.pi / 2) * starInProof_2 H z z) := by
  rw [expInProof_3, ← Complex.exp_add, ← Complex.exp_add, starIdentity_15, starEqStarRingEnd h z l]
  congr 1
  have := Complex.sub_conj (starInProof_2 H z l)
  push_cast at this
  change _ = _ * ((starInProof_2 H z l).im : ℂ) + _
  linear_combination (Real.pi / 2 : ℂ) * this

def AddSubgroupExpCondition (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (F : FinInProof (Fin g) → ℂ) (n : ℕ)
    (U : FinInProof (Fin g) →ₗ[ℝ] FinInProof (Fin g)) : Prop :=
  (∀ l ∈ addSubgroupInProof_14 g, U l ∈ addSubgroupInProof_14 g) ∧ (∀ x ∈ addSubgroupInProof_14 g, ∃ l ∈ addSubgroupInProof_14 g,
    ∃ y ∈ addSubgroupInProof_14 g, x = U l + (4 * n) • y) ∧
    ∀ a, n • a ∈ addSubgroupInProof_14 g → σ (expInProof_6 Ω a) = F (U a) ∧
      ∀ b, n • b ∈ addSubgroupInProof_14 g →
        σ (expInProof_3 (explicitBounds a b)) = expInProof_3 (explicitBounds (U a) (U b))

theorem addSubgroupMembership_29 (s : IsSymmPosDefCondition Ω) (σ : RingAut ℂ) :
    ∃ (Ω' : _) (F : FinInProof (Fin g) → ℂ)
    (Γ : AddSubgroup (FinInProof (Fin g) × FinInProof (Fin g))), IsSymmPosDefCondition Ω' ∧
      DifferentiableExpCondition Ω' 1 F ∧
    (∀ l ∈ addSubgroupInProof_14 g, ∀ x, F (x + 4 • l) = expInProof_3 (4 * explicitBounds x l) * F x) ∧
      (∀ x, (x, 0) ∈ Γ → x ∈ addSubgroupInProof_14 g) ∧
    ∀ n, n ≠ 0 → ∃ (U : _) (d : ℂ), AddSubgroupExpCondition Ω σ (d • F) n U ∧ ∀ a, n • a ∈ addSubgroupInProof_14 g →
      (U a, a) ∈ Γ := by
  obtain ⟨Λ, G, h⟩ := existsIdealWittVector s σ
  obtain ⟨H, ϑ, t, q1Impl, q2Impl, q3Impl⟩ := h.mulIdentity_234
  obtain ⟨pd, it⟩ := posDefEqN_2 h t q2Impl
  have sc : ∀ z y, (starInProof_2 ((16⁻¹ : ℝ) • H) z y).im = 16⁻¹ * linearMapBilinForm_5 H z y :=
    fun z y => by
    simp [starInProof_2, linearMapBilinForm_5, smul_mulVec]
  obtain ⟨Ω', N, m, x, s', n0, -, b1Impl, b2Impl, b3Impl, b4Impl⟩ := mIdentity_15 h.weierstrassPIdentity
    (pd.smul (show (0 : ℝ) < 16⁻¹ by norm_num)) fun l hl l' hl' => by
      obtain ⟨U, d, hU⟩ := q3Impl (16 * 1) (by omega)
      obtain ⟨u1, primrecGtUnpair⟩ := addSubgroupEqAdd_2 h (by omega) fun a ha => (hU a ha).1
      obtain ⟨a, a1, b, a2, rfl⟩ := primrecGtUnpair l hl
      obtain ⟨i, hi⟩ := it b a2 l' hl'
      obtain ⟨a', a3, b', a4Impl, e⟩ := primrecGtUnpair l' hl'
      obtain ⟨j, hj⟩ := it _ (u1 a a1) b' a4Impl
      obtain ⟨k, hk⟩ :=
        (mulIff_63 one_ne_zero (fun a ha => (hU a ha).2.2) a1 a3).1
        (by simpa using explicitBoundsEqK a1 a3)
      refine ⟨i + j + k, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hi, e, map_add,
        map_nsmul, hj, hk]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨rfl, rfl⟩ := b4Impl fun p hp l hl k => by
    obtain ⟨U, d, hU⟩ := q3Impl (16 * p) (by have := hp.pos; omega)
    obtain ⟨u1, primrecGtUnpair⟩ := addSubgroupEqAdd_2 h (by have := hp.pos; omega) fun a ha =>
      (hU a ha).1
    obtain ⟨a, a1, b, a2, rfl⟩ := primrecGtUnpair l hl
    obtain ⟨a', a3, rfl⟩ := lIdentity_18 (p := p) a1 fun l' hl' => by
      obtain ⟨i, hi⟩ := k _ (u1 l' hl')
      obtain ⟨j, hj⟩ := it b a2 _ (u1 l' hl')
      refine (mulIff_63 hp.ne_zero (fun a ha => (hU a ha).2.2) a1 hl').2 ⟨i - j,
        ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hj,
        nsmul_eq_mul] at hi
      push_cast at hi ⊢
      linarith
    exact ⟨_, add_mem (u1 a' a3) (nsmul_mem a2 16), by rw [map_nsmul, smul_add, mul_comm, mul_smul]⟩
  obtain ⟨P, hP⟩ := s'.existsToFunMapAdd
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : FinInProof (Fin g) ≃ₗ[ℝ] Fin g → ℂ, ∀ a, N *ᵥ explicitBounds_3 Ω' a = Ψ a :=
    ⟨P.toLinearEquiv.trans ((N.toLinearEquiv' (N.invertibleOfIsUnitDet n0.isUnit)).restrictScalars
      ℝ), fun a => hP ▸ rfl⟩
  have c1 : ∀ a b,
    linearMapBilinForm_5 H (N *ᵥ explicitBounds_3 Ω' a) (N *ᵥ explicitBounds_3 Ω' b) = 16 * explicitBounds a b :=
    fun a b => by
    rw [b3Impl, sc]
    ring
  have ho := expGt_30 s' t.wIdentity_2 c1 (differentiable_pi.1 t.diff 0)
  simp only [hΨ, one_smul] at ho c1 b1Impl b2Impl
  have four : ∀ x : FinInProof (Fin g), (4⁻¹ : ℝ) • 4 • x = x := fun x => by
    rw [smul_comm]
    exact xIdentity_92 four_ne_zero x
  refine ⟨Ω', _, G.comap (Ψ.toAddEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id _)), s', ho,
    fun l hl x => ?_, fun x hx => b1Impl x ((h.fst _).1 hx), fun n hn => ?_⟩
  · rw [smul_add, four, map_add, q1Impl _ (b2Impl l hl), Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      expIdentity_277 t.wIdentity_2, c1, explicitBoundsIdentity, mul_assoc]
    congr 2
    push_cast
    ring
  obtain ⟨U, d, hU⟩ := q3Impl (4 * n) (by omega)
  obtain ⟨u1, primrecGtUnpair⟩ := addSubgroupEqAdd_2 h (by omega) fun a ha => (hU a ha).1
  have r : ∀ a, n • a ∈ addSubgroupInProof_14 g → (4 * n) • (4⁻¹ : ℝ) • a ∈ addSubgroupInProof_14 g := fun a ha => by
    rwa [smul_comm, mul_smul, four]
  refine ⟨Ψ.symm.toLinearMap ∘ₗ U, d, ⟨fun l hl => b1Impl _ (by simpa using u1 l hl), fun x hx => ?_,
    fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun a ha => by
      simpa using (hU a (by rw [mul_smul]; exact nsmul_mem ha 4)).1⟩
  · obtain ⟨l, l1, y, y1Impl, e⟩ := primrecGtUnpair _ (b2Impl x hx)
    exact ⟨l, l1, Ψ.symm y, b1Impl _ (by simpa using y1Impl), Ψ.injective (by
      simpa [-nsmul_eq_mul] using e)⟩
  · have := congrFun (hU _ (r a ha)).2.1 0
    rw [subalgebraOpens_2, expDifferentiable, show explicitBounds_4 (0 : FactorialCarrier (Fin g) 4) = 0 by
      ext <;> simp [explicitBounds_4], smul_smul] at this
    simpa [explicitBounds, expEqOne, mul_assoc] using this
  · have := (hU _ (r a ha)).2.2 _ (r b hb)
    change _ = expInProof_3 (linearMapBilinForm_5 H _ _) at this
    rw [← Ψ.apply_symm_apply (U _), ← Ψ.apply_symm_apply (U ((4⁻¹ : ℝ) • b)), c1] at this
    simp only [map_smul, explicitBoundsIdentity, explicitBoundsIdentity_2] at this
    convert this using 2
    · congr 1
      push_cast
      ring
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      push_cast
      ring

end ExplicitBounds.ThetaFunctions.PermEquivPermPhaseData

end

section
open ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.ThetaFunctions.PermEquivPermPhaseData

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : intermediateFieldAlgebraicClosure_2}
  {e : algebraicClosureInProof →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (FinInProof (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × FinInProof (Fin g))}
variable {Ω' : Matrix (Fin g) (Fin g) ℂ} {F : FinInProof (Fin g) → ℂ}

theorem mNeAddSubgroup {a : FinInProof (Fin g)} (h : ExplicitBoundsCondition_3 a) :
    ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ addSubgroupInProof_14 g :=
  let ⟨m, l, a, b⟩ := h
  ⟨m, a, addSubgroupIff_12.2 ⟨l, by rw [← b, Nat.cast_smul_eq_nsmul]⟩⟩

theorem existsAddSubgroupExp (s : IsSymmPosDefCondition Ω) (σ : RingAut ℂ) :
    ∃ (Ω' : _) (F : FinInProof (Fin g) → ℂ), IsSymmPosDefCondition Ω' ∧
    DifferentiableExpCondition Ω' 1 F ∧ (∀ l ∈ addSubgroupInProof_14 g, ∀ x,
      F (x + 4 • l) = expInProof_3 (4 * explicitBounds x l) * F x) ∧
    (∃ x, ExplicitBoundsCondition_3 x ∧ F x ≠ 0) ∧ ∀ n, n ≠ 0 → ∃ U, AddSubgroupExpCondition Ω σ F n U := by
  obtain ⟨Ω', F, Γ, s', h, p, z, k⟩ := addSubgroupMembership_29 s σ
  obtain ⟨a, a1, a2⟩ :=
    denseInProof_9.exists_mem_open
    (isOpen_ne_fun s.isOpenUnivDifferentiableOnConst.continuousInProof
    (continuous_const (y := 0))) (Function.ne_iff.1 s.valueNeZero_35)
  obtain ⟨m, m0, hm⟩ := mNeAddSubgroup a1
  have finsuppAntidiagIffDegree : ∀ {n : ℕ} (k : ℕ) {a}, n • a ∈ addSubgroupInProof_14 g → (k * n) • a ∈ addSubgroupInProof_14 g :=
    fun k a e => by
    rw [mul_smul]
    exact nsmul_mem e k
  obtain ⟨U₀, d₀, ⟨u1, -, primrecGtUnpair⟩, wittVector⟩ := k (m * (4 * m)) (by positivity)
  have e0 := (primrecGtUnpair a (by rw [mul_comm]; exact finsuppAntidiagIffDegree _ hm)).1
  have ne : (d₀ • F) (U₀ a) ≠ 0 := e0 ▸ (map_ne_zero σ).2 a2
  refine ⟨Ω', d₀ • F, s', h.smul _, fun l hl x => by
    simp only [Pi.smul_apply, p l hl, smul_eq_mul]; ring,
    ⟨_, (addSubgroupIff_12.1 (u1 _ hm)).elim fun l e => ⟨m, l, m0, by
      rw [e, map_nsmul, Nat.cast_smul_eq_nsmul]⟩, ne⟩, fun n n0 => ?_⟩
  obtain ⟨U, d, ⟨v1, v2, v3⟩, gLePow⟩ := k (n * (m * (4 * m))) (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c, a = (4 * m) • c := ⟨_, (xIdentity_92 (by omega) a).symm⟩
  rw [← mul_smul] at hm
  have l1 := z (U c - U₀ c) (by simpa using sub_mem (gLePow c (finsuppAntidiagIffDegree n hm)) (wittVector c hm))
  have e1 := (v3 ((4 * m) • c) (finsuppAntidiagIffDegree n (by
    rw [smul_comm]; exact nsmul_mem hm _))).1
  obtain ⟨i, hi⟩ := explicitBoundsEqK (u1 _ hm) l1
  rw [show U ((4 * m) • c) = U₀ ((4 * m) • c) + 4 • m • (U c - U₀ c) by
    rw [map_nsmul, map_nsmul, ← mul_smul, smul_sub, add_sub_cancel], e0, Pi.smul_apply,
    Pi.smul_apply, p _ (nsmul_mem l1 m), expIdentity_9 (t := 0) (2 * i) (by
      rw [mul_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, explicitBoundsIdentity] at hi
      rw [← Nat.cast_smul_eq_nsmul ℝ m, explicitBoundsIdentity_2, hi]
      push_cast
      ring), expEqOne, one_mul] at e1
  obtain rfl : d₀ = d := mul_right_cancel₀ (right_ne_zero_of_mul ne) e1
  have modelInProof_6 : ∀ {a}, n • a ∈ addSubgroupInProof_14 g → (n * (m * (4 * m))) • a ∈ addSubgroupInProof_14 g := fun e => by
    rw [mul_comm]
    exact finsuppAntidiagIffDegree _ e
  refine ⟨U, v1, fun x hx => ?_, fun a ha => ⟨(v3 a (modelInProof_6 ha)).1, fun b hb =>
    (v3 a (modelInProof_6 ha)).2 b (modelInProof_6 hb)⟩⟩
  obtain ⟨l, b1Impl, y, b2Impl, e⟩ := v2 x hx
  exact ⟨l, b1Impl, _, nsmul_mem b2Impl (m * (4 * m)), by rw [e, smul_smul, mul_assoc 4 n]⟩

theorem expDifferentiableEqMul (s : IsSymmPosDefCondition Ω) (p : ∀ l ∈ addSubgroupInProof_14 g,
    ∀ x, F (x + 4 • l) = expInProof_3 (4 * explicitBounds x l) * F x)
    {n : ℕ} (hn : n ≠ 0) {U} (h : AddSubgroupExpCondition Ω σ F n U) {b} (hb : b ∈ addSubgroupInProof_14 g) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ x, n • x ∈ addSubgroupInProof_14 g → expDifferentiable 1 b F x = ε * F x := by
  obtain ⟨u1, primrecGtUnpair, wittVector⟩ := h
  obtain ⟨l, a1, l₂, a2, rfl⟩ := primrecGtUnpair b hb
  obtain ⟨k, rfl⟩ := addSubgroupIff_12.1 a1
  refine ⟨(-1) ^ (k.1 ⬝ᵥ k.2), by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp,
    fun x hx => ?_⟩
  obtain ⟨a, a3, l₁, a4Impl, e⟩ := primrecGtUnpair _ hx
  obtain ⟨a, rfl⟩ : ∃ c, a = n • c := ⟨_, (xIdentity_92 hn a).symm⟩
  obtain rfl : x = U a + 4 • l₁ := nsmul_right_injective hn (by
    simp only [e, smul_add, map_nsmul, smul_smul, mul_comm])
  have c1 := congrArg σ (congrFun (s.expDifferentiableEqPow k) a)
  rw [expDifferentiable, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, Complex.ofReal_one, one_mul,
    (wittVector a a3).1,
    (wittVector _ (nsmul_mem a1 n)).2 a a3, (wittVector _ (by
      rw [smul_add]; exact add_mem a3 (nsmul_mem a1 n))).1, map_add, map_zpow₀, map_neg,
    map_one] at c1
  have m := u1 _ a1
  have prodEqMul := nsmul_mem a2 n
  rw [mul_smul]
  generalize U (explicitBounds_2 k) = β, U a = y, n • l₂ = l₃ at c1 m prodEqMul ⊢
  obtain ⟨i, hi⟩ := explicitBoundsEqK m a4Impl
  obtain ⟨j, hj⟩ := explicitBoundsEqK m prodEqMul
  obtain ⟨o, ho⟩ := explicitBoundsEqK prodEqMul a4Impl
  rw [expDifferentiable, add_add_add_comm, ← smul_add, p _ (add_mem a4Impl prodEqMul), p _ a4Impl,
    mul_left_comm ((-1) ^ _), ← c1,
    ← mul_assoc, ← mul_assoc, ← expIdentity_4, ← expIdentity_4]
  congr 1
  refine expIdentity_9 (4 * i + 2 * j + 8 * o) ?_
  simp only [← Nat.cast_smul_eq_nsmul ℝ, explicitBoundsIdentity_3, explicitBoundsIdentity_5,
    explicitBoundsIdentity,
    explicitBoundsIdentity_2, hi, hj, ho, dotProductCommEq (a := l₃) (b := y)]
  push_cast
  ring

theorem submoduleDistinct_5 (h : IsSymmPosDefCondition Ω) (σ : RingAut ℂ) :
    ∃ Ω' F, IsSymmPosDefCondition Ω' ∧ ExpDifferentiableExplicitBounds Ω' (submoduleInProof_55 _) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : ExplicitBoundsCarrier (Fin g) →ₗ[ℚ] ExplicitBoundsCarrier (Fin g), (∀ l ∈ submoduleInProof_55 _,
      U l ∈ submoduleInProof_55 _) ∧ ∀ a, N • a ∈ submoduleInProof_55 _ →
      σ (expInProof_6 Ω (explicitBounds_6 a)) = F (explicitBounds_6 (U a)) ∧
        ∀ b, N • b ∈ submoduleInProof_55 _ →
          σ (expInProof_3 (explicitBounds_7 a b : ℚ)) = expInProof_3 (explicitBounds_7 (U a) (U b) : ℚ) := by
  obtain ⟨Ω', F, s, h1, p, ⟨x, x1, x2Impl⟩, k⟩ := existsAddSubgroupExp h σ
  refine ⟨Ω', F, s, ⟨h1, fun b hb => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨m, m0, hm⟩ := mNeAddSubgroup x1
    refine ⟨expDifferentiable 1 (explicitBounds_6 b) F x / F x, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := k m m0
      obtain ⟨ε, e1, e2⟩ :=
        expDifferentiableEqMul h p m0 hU (addSubgroupIffSubmodule_4.2 hb)
      rwa [e2 x hm, mul_div_cancel_right₀ _ x2Impl]
    · refine Continuous.ext_on denseInProof_9 (h1.expDifferentiable s _).continuousInProof
        (h1.smul _).continuousInProof
        fun y hy => ?_
      obtain ⟨n, n0, hn⟩ := mNeAddSubgroup hy
      obtain ⟨U, hU⟩ := k (m * n) (by positivity)
      obtain ⟨ε, -, e2⟩ := expDifferentiableEqMul h p (by
        positivity) hU (addSubgroupIffSubmodule_4.2 hb)
      rw [e2 x (by rw [mul_comm, mul_smul]; exact nsmul_mem hm _), mul_div_cancel_right₀ _ x2Impl]
      exact e2 y (by rw [mul_smul]; exact nsmul_mem hn _)
  · obtain ⟨U, u1, -, primrecGtUnpair⟩ := k N hN
    obtain ⟨U', v1, v2⟩ := submoduleMembership_43 u1
    have e : ∀ a b : ExplicitBoundsCarrier (Fin g),
      ((explicitBounds_7 a b : ℚ) : ℂ) = (explicitBounds (explicitBounds_6 a) (explicitBounds_6 b) : ℝ) :=
      fun a b => by
      simp [explicitBounds, explicitBounds_7, explicitBounds_6, dotProduct]
    exact ⟨U', v2, fun a ha => ⟨v1 a ▸ (primrecGtUnpair _ (addSubgroupIffSubmodule_3.2 ha)).1, fun b hb => by
      rw [e, e, v1, v1,
        (primrecGtUnpair _ (addSubgroupIffSubmodule_3.2 ha)).2 _ (addSubgroupIffSubmodule_3.2 hb)]⟩⟩

theorem injectiveRingHom_4 {c E θ} {Φ : algebraicClosureInProof_2 M →* AddMonoid.End
    (ExplicitBoundsCarrier (Fin g) ⧸ submoduleInProof_55 (Fin g))} (h : AlgebraicClosureMatrixExpConstrData e Ω c E θ)
    (hc : c ≠ 0) (k : AddMonoidEndSubmoduleQuotientAddData E θ Φ)
    (u : ∃ m, ∀ g : algebraicClosureInProof_2 M, PrimeAlgebraicClosureCondition m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    AlgebraicClosureAddMonoidEndConstr E θ Φ := by
  refine ⟨fun r hr => EvenSubmoduleCardAddSubgroupData.keyMvPolynomial e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.polynomialMvPolynomial] using expGt_2 h.sg (r := r) (by
      omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable algebraicClosureInProof := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ algebraicClosureInProof := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ algebraicClosureInProof).trans (by simp))
  obtain ⟨σ, hσ⟩ := existsExplicitBounds e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, f3Impl⟩ := submoduleDistinct_5 h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q =>
    ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [expDifferentiable, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (f3Impl N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.polynomialMvPolynomial, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end ExplicitBounds.ThetaFunctions.PermEquivPermPhaseData

end
