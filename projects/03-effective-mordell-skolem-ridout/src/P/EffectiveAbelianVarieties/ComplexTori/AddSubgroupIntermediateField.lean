import P.EffectiveAbelianVarieties.ComplexTori.BilinFormNsmulRightInjective
import P.EffectiveAbelianVarieties.ComplexTori.DistBound
import P.EffectiveAbelianVarieties.ComplexTori.PosDecAltData
import P.EffectiveAbelianVarieties.ComplexTori.ExistsExpSymAddSubgroup

namespace subgroupInProof_3.J

open Matrix AlgebraicNumberSetting ComplexTori ComplexTori.T ChartsAndUniformization ThetaCharacteristics.K Filter Topology SpanBoundArithmeticActionCondition
open scoped ComplexOrder
variable {g : ℕ} {Ω Ω' H N : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))} {ϑ : (Fin g → ℂ) → toLexInProof (Fin g) 4 → ℂ}

noncomputable def linearMapBilinForm_6 (H : Matrix (Fin g) (Fin g) ℂ) : LinearMap.BilinForm ℝ (Fin g → ℂ) :=
  LinearMap.mk₂ ℝ (fun a b => (relIndexIdentity H a b).im) (fun _ _ _ => by simp [relIndexIdentity, mulVec_add])
    (fun _ _ _ => by simp [relIndexIdentity, mulVec_smul]) (fun _ _ _ => by simp [relIndexIdentity]) fun _ _ _ => by simp [relIndexIdentity]

theorem posDefEqN (h : expSym Ω σ Λ (addSubgroupInProof g) G) (t : AddSubgroupMatrixWIdentityData Λ H ϑ)
    (k : ∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (inlIdentity 4 Ω a b)) = c • ϑ z) :
    H.PosDef ∧ ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, linearMapBilinForm_6 H l l' = n := by
  obtain ⟨c₀, h₀⟩ := k 0 0 (zero_mem _)
  have x0 : c₀ • ϑ 0 ≠ 0 := fun e => (inlIdentity_11 h.sg).ne 0 (funext fun b => by
    simpa using congrFun (h₀.trans e) b)
  obtain ⟨a1, a2, a3⟩ := t.aIdentity h.weierstrassPIdentity fun e => x0 (by simp [e])
  refine ⟨a1.posDef_iff_isUnit.2 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero H.mulVecLin).2 fun v hvImpl => ?_)), a2⟩
  obtain ⟨L, l1, l2Impl⟩ := addSubgroupIff_3 h.sg
  have m : ∀ r : ℝ, r • v ∈ Λ := fun r => by
    obtain ⟨a, ha⟩ := h.left (r • v)
    obtain ⟨c, hc⟩ := k _ _ ha
    rw [← zero_add (r • v), a3 _ (by rw [mulVec_smul, show H *ᵥ v = 0 from hvImpl, smul_zero]),
      ← inv_smul_smul₀ (left_ne_zero_of_smul x0) (ϑ 0), ← h₀, smul_smul] at hc
    have e : inlIdentity 4 Ω a = σ.symm (c * c₀⁻¹) • inlIdentity 4 Ω 0 := funext fun b => σ.injective (by
      simpa using congrFun hc b)
    rw [h.sg.inlIdentityEqPow, h.sg.inlIdentityEqPow, smul_smul, ← eq_inv_smul_iff₀ (valueNeZero _), smul_smul] at e
    have := (l2Impl.inj _ _).1 ⟨_, e⟩
    rw [show mapsToIdentity Ω 0 = 0 by ext; simp [mapsToIdentity, ofRealIdentity, mulVec, dotProduct], sub_zero, l1, ← h.snd] at this
    simpa [h.fst] using sub_mem ha this
  have := h.weierstrassPIdentity.1
  simpa using PreconnectedSpace.constant (f := fun r : ℝ => (⟨r • v, m r⟩ : Λ)) inferInstance
    (by fun_prop) (x := 1) (y := 0)

theorem xIdentity_66 {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : n ≠ 0) (x : E) :
    n • (n : ℝ)⁻¹ • x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

theorem addSubgroupEqAdd (h : expSym Ω σ Λ (addSubgroupInProof g) G) {n : ℕ} (hn : n ≠ 0) {U : V (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, n • a ∈ addSubgroupInProof g → (U a, a) ∈ G) : (∀ l ∈ addSubgroupInProof g, U l ∈ Λ) ∧
      ∀ x ∈ Λ, ∃ l ∈ addSubgroupInProof g, ∃ y ∈ Λ, x = U l + n • y := by
  refine ⟨fun l hl => by simpa [h.fst] using sub_mem (k l (nsmul_mem hl n)) ((h.snd l).2 hl),
    fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := h.left ((n : ℝ)⁻¹ • x)
  have b : n • a ∈ addSubgroupInProof g := by
    simpa [xIdentity_66 hn, h.snd] using sub_mem (nsmul_mem ha n) ((h.fst x).2 hx)
  refine ⟨_, b, _, by simpa [h.fst] using sub_mem ha (k a b), ?_⟩
  rw [smul_sub, xIdentity_66 hn, map_nsmul, add_sub_cancel]

theorem symEqK {l l' : V (Fin g)} (h : l ∈ addSubgroupInProof g) (h' : l' ∈ addSubgroupInProof g) : ∃ k : ℤ, sym l l' = k := by
  obtain ⟨l, rfl⟩ := ExtBasisNsmulRightInjectiveTheory.addSubgroupIff_2.1 h
  obtain ⟨l', rfl⟩ := ExtBasisNsmulRightInjectiveTheory.addSubgroupIff_2.1 h'
  exact ⟨_, symEqSub _ _⟩

theorem mulIff_54 {t : ℝ} : ex (2 * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun e => ?_, fun e => by rw [e]; push_cast; ring⟩
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
    (show _ * (t : ℂ) = _ * (k : ℂ) by linear_combination e)

theorem symIffMul {p : ℕ} (hp : p ≠ 0) {U : V (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, (16 * p) • a ∈ addSubgroupInProof g → ∀ b, (16 * p) • b ∈ addSubgroupInProof g →
      σ (ex (16 * sym a b)) = ex (linearMapBilinForm_6 H (U a) (U b))) {l l'} (h : l ∈ addSubgroupInProof g) (h' : l' ∈ addSubgroupInProof g) :
    (∃ k : ℤ, sym l l' = p * k) ↔ ∃ k : ℤ, linearMapBilinForm_6 H (U l) (U l') = 16 * (p * k) := by
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have := k (((2 * p : ℕ) : ℝ)⁻¹ • l) (by
    rw [show 16 * p = 8 * (2 * p) by ring, mul_smul, xIdentity_66 (by omega)]
    exact nsmul_mem h _) (((4 : ℕ) : ℝ)⁻¹ • l') (by
    rw [show 16 * p = 4 * p * 4 by ring, mul_smul, xIdentity_66 (by omega)]
    exact nsmul_mem h' _)
  simp only [map_smul, LinearMap.smul_apply, symIdentity, symIdentity_3, smul_eq_mul] at this
  replace this : σ (ex (2 * (sym l l' / p : ℝ))) = ex (2 * (linearMapBilinForm_6 H (U l) (U l') / (16 * p) : ℝ)) := by
    convert this using 2
    · congr 1
      push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  have e := mulIff_54.symm.trans (((EmbeddingLike.map_eq_one_iff (f := σ)).symm.trans
    (by rw [this])).trans mulIff_54)
  simp only [div_eq_iff p0, div_eq_iff (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) p0)] at e
  simpa only [mul_comm, mul_left_comm, mul_assoc] using e

theorem lIdentity_17 {p : ℕ} {l : V (Fin g)} (h : l ∈ addSubgroupInProof g)
    (k : ∀ l' ∈ addSubgroupInProof g, ∃ k : ℤ, sym l l' = p * k) : ∃ l' ∈ addSubgroupInProof g, l = p • l' := by
  obtain ⟨x, rfl⟩ := ExtBasisNsmulRightInjectiveTheory.addSubgroupIff_2.1 h
  choose a ha using fun i => k _ (ExtBasisNsmulRightInjectiveTheory.addSubgroupIff_2.2 ⟨(0, Pi.single i 1), rfl⟩)
  choose b hb using fun i => k _ (ExtBasisNsmulRightInjectiveTheory.addSubgroupIff_2.2 ⟨(-Pi.single i 1, 0), rfl⟩)
  simp only [symEqSub] at ha hb
  refine ⟨_, ExtBasisNsmulRightInjectiveTheory.addSubgroupIff_2.2 ⟨(a, b), rfl⟩, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · simpa [weierstrassPIdentity] using ha i
  · simpa [weierstrassPIdentity] using hb i

theorem expGt_28 (s : subringMvPolynomial Ω) (h : H.IsHermitian)
    (k : ∀ a b, linearMapBilinForm_6 H (N *ᵥ mapsToIdentity Ω a) (N *ᵥ mapsToIdentity Ω b) = 16 * sym a b) {f : (Fin g → ℂ) → ℂ}
    (d : Differentiable ℂ f) : OpensDifferentiableAtToMulData Ω 1 fun a => Complex.exp (-(Real.pi / 2) *
      relIndexIdentity H (N *ᵥ mapsToIdentity Ω ((4⁻¹ : ℝ) • a)) (N *ᵥ mapsToIdentity Ω ((4⁻¹ : ℝ) • a))) *
        f (N *ᵥ mapsToIdentity Ω ((4⁻¹ : ℝ) • a)) := by
  have e : ∀ z y, relIndexIdentity (Nᴴ * H * N) z y = relIndexIdentity H (N *ᵥ z) (N *ᵥ y) := fun z y => by
    simp only [relIndexIdentity, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  obtain ⟨q, q1Impl, q2Impl⟩ := StarDotProductStarTwoStepInductionTheory.differentiableAtGtTop s (isHermitian_conjTranspose_mul_mul N h) fun a b => e _ _ ▸ k a b
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  have n : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z :=
    N.mulVecLin.toContinuousLinearMap.differentiable
  refine ⟨fun z => Complex.exp (-(Real.pi / 2) * q ((4⁻¹ : ℝ) • z)) * f (N *ᵥ (4⁻¹ : ℝ) • z),
    by fun_prop, fun a => ?_⟩
  have e1 : mapsToIdentity Ω ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℝ) • mapsToIdentity Ω a := hP ▸ map_smul P _ _
  have e2 : ofRealIdentity ((4⁻¹ : ℝ) • a).1 = (4⁻¹ : ℝ) • ofRealIdentity a.1 := by ext; simp [ofRealIdentity]
  simp only [← e1, q2Impl, e, ex, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [e2, e1, smul_dotProduct, dotProduct_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem expIdentity_278 (h : H.IsHermitian) {z l : Fin g → ℂ} :
    Complex.exp (-(Real.pi / 2) * relIndexIdentity H (z + l) (z + l)) *
      Complex.exp (Real.pi * (relIndexIdentity H z l + relIndexIdentity H l l / 2)) =
    ex (linearMapBilinForm_6 H z l) * Complex.exp (-(Real.pi / 2) * relIndexIdentity H z z) := by
  rw [ex, ← Complex.exp_add, ← Complex.exp_add, StarDotProductStarTwoStepInductionTheory.addIdentity_80, StarDotProductStarTwoStepInductionTheory.starRingEndIdentity h z l]
  congr 1
  have := Complex.sub_conj (relIndexIdentity H z l)
  push_cast at this
  change _ = _ * ((relIndexIdentity H z l).im : ℂ) + _
  linear_combination (Real.pi / 2 : ℂ) * this

def AddSubgroupIntermediateField_3 (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (F : V (Fin g) → ℂ) (n : ℕ)
    (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop :=
  (∀ l ∈ addSubgroupInProof g, U l ∈ addSubgroupInProof g) ∧ (∀ x ∈ addSubgroupInProof g, ∃ l ∈ addSubgroupInProof g, ∃ y ∈ addSubgroupInProof g, x = U l + (4 * n) • y) ∧
    ∀ a, n • a ∈ addSubgroupInProof g → σ (intermediateFieldInProof Ω a) = F (U a) ∧
      ∀ b, n • b ∈ addSubgroupInProof g → σ (ex (sym a b)) = ex (sym (U a) (U b))

theorem existsAddSubgroupAddSubgroup (s : subringMvPolynomial Ω) (σ : RingAut ℂ) : ∃ (Ω' : _) (F : V (Fin g) → ℂ)
    (Γ : AddSubgroup (V (Fin g) × V (Fin g))), subringMvPolynomial Ω' ∧ OpensDifferentiableAtToMulData Ω' 1 F ∧
    (∀ l ∈ addSubgroupInProof g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x) ∧ (∀ x, (x, 0) ∈ Γ → x ∈ addSubgroupInProof g) ∧
    ∀ n, n ≠ 0 → ∃ (U : _) (d : ℂ), AddSubgroupIntermediateField_3 Ω σ (d • F) n U ∧ ∀ a, n • a ∈ addSubgroupInProof g → (U a, a) ∈ Γ := by
  obtain ⟨Λ, G, h⟩ := existsExpSymAddSubgroup s σ
  obtain ⟨H, ϑ, t, q1Impl, q2Impl, q3Impl⟩ := h.distBound_4
  obtain ⟨pd, it⟩ := posDefEqN h t q2Impl
  have sc : ∀ z y, (relIndexIdentity ((16⁻¹ : ℝ) • H) z y).im = 16⁻¹ * linearMapBilinForm_6 H z y := fun z y => by
    simp [relIndexIdentity, linearMapBilinForm_6, smul_mulVec]
  obtain ⟨Ω', N, m, x, s', n0, -, b1Impl, b2Impl, b3Impl, b4Impl⟩ := mIdentity_14 h.weierstrassPIdentity
    (pd.smul (show (0 : ℝ) < 16⁻¹ by norm_num)) fun l hl l' hl' => by
      obtain ⟨U, d, hU⟩ := q3Impl (16 * 1) (by omega)
      obtain ⟨u1, primrecGtUnpair⟩ := addSubgroupEqAdd h (by omega) fun a ha => (hU a ha).1
      obtain ⟨a, a1, b, a2, rfl⟩ := primrecGtUnpair l hl
      obtain ⟨i, hi⟩ := it b a2 l' hl'
      obtain ⟨a', a3, b', a4Impl, e⟩ := primrecGtUnpair l' hl'
      obtain ⟨j, hj⟩ := it _ (u1 a a1) b' a4Impl
      obtain ⟨k, hk⟩ := (symIffMul one_ne_zero (fun a ha => (hU a ha).2.2) a1 a3).1
        (by simpa using symEqK a1 a3)
      refine ⟨i + j + k, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hi, e, map_add,
        map_nsmul, hj, hk]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨rfl, rfl⟩ := b4Impl fun p hp l hl k => by
    obtain ⟨U, d, hU⟩ := q3Impl (16 * p) (by have := hp.pos; omega)
    obtain ⟨u1, primrecGtUnpair⟩ := addSubgroupEqAdd h (by have := hp.pos; omega) fun a ha => (hU a ha).1
    obtain ⟨a, a1, b, a2, rfl⟩ := primrecGtUnpair l hl
    obtain ⟨a', a3, rfl⟩ := lIdentity_17 (p := p) a1 fun l' hl' => by
      obtain ⟨i, hi⟩ := k _ (u1 l' hl')
      obtain ⟨j, hj⟩ := it b a2 _ (u1 l' hl')
      refine (symIffMul hp.ne_zero (fun a ha => (hU a ha).2.2) a1 hl').2 ⟨i - j, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hj,
        nsmul_eq_mul] at hi
      push_cast at hi ⊢
      linarith
    exact ⟨_, add_mem (u1 a' a3) (nsmul_mem a2 16), by rw [map_nsmul, smul_add, mul_comm, mul_smul]⟩
  obtain ⟨P, hP⟩ := s'.algebraMapEqAeval
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : V (Fin g) ≃ₗ[ℝ] Fin g → ℂ, ∀ a, N *ᵥ mapsToIdentity Ω' a = Ψ a :=
    ⟨P.toLinearEquiv.trans ((N.toLinearEquiv' (N.invertibleOfIsUnitDet n0.isUnit)).restrictScalars
      ℝ), fun a => hP ▸ rfl⟩
  have c1 : ∀ a b, linearMapBilinForm_6 H (N *ᵥ mapsToIdentity Ω' a) (N *ᵥ mapsToIdentity Ω' b) = 16 * sym a b := fun a b => by
    rw [b3Impl, sc]
    ring
  have ho := expGt_28 s' t.wIdentity_2 c1 (differentiable_pi.1 t.diff 0)
  simp only [hΨ, one_smul] at ho c1 b1Impl b2Impl
  have four : ∀ x : V (Fin g), (4⁻¹ : ℝ) • 4 • x = x := fun x => by
    rw [smul_comm]
    exact xIdentity_66 four_ne_zero x
  refine ⟨Ω', _, G.comap (Ψ.toAddEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id _)), s', ho,
    fun l hl x => ?_, fun x hx => b1Impl x ((h.fst _).1 hx), fun n hn => ?_⟩
  · rw [smul_add, four, map_add, q1Impl _ (b2Impl l hl), Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      expIdentity_278 t.wIdentity_2, c1, symIdentity, mul_assoc]
    congr 2
    push_cast
    ring
  obtain ⟨U, d, hU⟩ := q3Impl (4 * n) (by omega)
  obtain ⟨u1, primrecGtUnpair⟩ := addSubgroupEqAdd h (by omega) fun a ha => (hU a ha).1
  have r : ∀ a, n • a ∈ addSubgroupInProof g → (4 * n) • (4⁻¹ : ℝ) • a ∈ addSubgroupInProof g := fun a ha => by
    rwa [smul_comm, mul_smul, four]
  refine ⟨Ψ.symm.toLinearMap ∘ₗ U, d, ⟨fun l hl => b1Impl _ (by simpa using u1 l hl), fun x hx => ?_,
    fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun a ha => by
      simpa using (hU a (by rw [mul_smul]; exact nsmul_mem ha 4)).1⟩
  · obtain ⟨l, l1, y, y1Impl, e⟩ := primrecGtUnpair _ (b2Impl x hx)
    exact ⟨l, l1, Ψ.symm y, b1Impl _ (by simpa using y1Impl), Ψ.injective (by
      simpa [-nsmul_eq_mul] using e)⟩
  · have := congrFun (hU _ (r a ha)).2.1 0
    rw [ThetaCharacteristics.K.inlIdentity, algebraicIndependentEqZero, show mvPolynomialEqAeval (0 : toLexInProof (Fin g) 4) = 0 by ext <;> simp [mvPolynomialEqAeval], smul_smul] at this
    simpa [sym, oneIdentity, mul_assoc] using this
  · have := (hU _ (r a ha)).2.2 _ (r b hb)
    change _ = ex (linearMapBilinForm_6 H _ _) at this
    rw [← Ψ.apply_symm_apply (U _), ← Ψ.apply_symm_apply (U ((4⁻¹ : ℝ) • b)), c1] at this
    simp only [map_smul, symIdentity, symIdentity_3] at this
    convert this using 2
    · congr 1
      push_cast
      ring
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      push_cast
      ring

end subgroupInProof_3.J
