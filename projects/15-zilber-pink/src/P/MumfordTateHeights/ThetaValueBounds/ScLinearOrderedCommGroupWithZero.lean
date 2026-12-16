import P.MumfordTateHeights.ThetaValueBounds.AffineHeightEqLogHeight

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds.I
open Matrix Complex OptimalSubvarieties.ThetaGaloisOrbits
open ThetaFunctions (subringIdentity toSubmoduleInProof finrankIdentity subringInProof_7 intermediateFieldInProof SubringCondition_5 mulMemOfReal)
variable {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ'] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
  {θ : (ι → ℝ) → ℂ}

def wt {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (a : ℂ)
    (N : ℕ) (P : ι → ℝ) : Γ := dNotMemAdjoin ν (a⁻¹ • isAlgClosedIsLocalRing E θ N P)

theorem detLog (tr : FlipClosedCondition) (subIsSymm : numberFieldInProof) : ∃ e : ℕ, ∀ {E : Matrix ι ι ℤ} {J θ g H c₀}, intermediateFieldInProof E J θ → SubringCondition_5 g E θ → subgroupInProof_19 θ → 0 < H →
    isAlgClosedIsLocalRing E θ (4 * H) 0 c₀ ≠ 0 → ∀ (P Q : ι → ℝ) (n : ℕ), 0 < n → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
      (ν : ℂ →*₀ Γ) t, MatrixSubmoduleArithmeticAction ν t → ∀ C w, C = t ^ 2 ^ Fintype.card ι * dNotMemAdjoin ν ![1, 1 / 2] ^ g * dNotMemAdjoin ν (rtImpl (isAlgClosedIsLocalRing E θ (4 * H) 0)) →
      w = wt ν E θ (isAlgClosedIsLocalRing E θ (4 * H) 0 c₀) →
      (w (4 * H) (P + Q) * w (4 * H) (P - Q) ≤ C ^ e * (w (4 * H) P * w (4 * H) Q) ^ 2 ∧
        (w (4 * H) P * w (4 * H) Q) ^ 2 ≤ C ^ e * (w (4 * H) (P + Q) * w (4 * H) (P - Q))) ∧
      w (4 * H) P ^ n ^ 2 ≤ C ^ (e * (n ^ 2 + 1)) * w (4 * H) (n • P) ∧ w (4 * H * n) P ≤ C ^ e * w (4 * H) P := by
  obtain ⟨e, h⟩ := tr
  refine ⟨e, fun {E J θ g H c₀} T q nz H0 h0 P Q n n0 Γ _ ν t p C w hC hw => ?_⟩
  have v : ∀ m : Fin 2 → ℤ, (of fun i => ![P i, Q i]) *ᵥ toSubmoduleInProof m = (m 0 : ℝ) • P + (m 1 : ℝ) • Q := fun m =>
    funext fun i => by simp [mulVec, dotProduct, toSubmoduleInProof, mul_comm]
  have s := subIsSymm ι E J θ g H n 2 (of fun i => ![P i, Q i]) 0 c₀ T q nz H0 n0 h0 Γ ν t p
  obtain ⟨φ, ψ, s1, s2, s3Impl, s4Impl⟩ : ∃ φ ψ, submoduleInProof_25 (n • AddMonoidHom.inl (ι → ℤ) (Fin 2 → ℤ)) (2 * H)
      (t ^ 2 ^ Fintype.card ι * dNotMemAdjoin ν ![1, 1 / 2] ^ g) (dNotMemAdjoin ν (rtImpl (isAlgClosedIsLocalRing E θ (4 * H) 0))) φ ψ ∧ (∀ a, ψ a ≠ 0) ∧
      (∀ m, ψ (0, m) = w (4 * H) ((m 0 : ℝ) • P + (m 1 : ℝ) • Q)) ∧
      ∀ a, ν ((isAlgClosedIsLocalRing E θ (4 * H) 0 c₀)⁻¹ * subringInProof_7 E (finrankIdentity (4 * H * n) a) θ P) = φ (a, ![1, 0]) :=
    ⟨_, _, s.1, s.2, fun m => hw ▸ congrArg (dNotMemAdjoin ν) (funext fun c => by
      rw [Prod.mk_add_mk, zero_add, add_zero, unitsEqMul_2, v, zero_mulVec, dotProduct_zero, exp_zero, mul_one,
        div_eq_inv_mul, show finrankIdentity (4 * H * n) (fun i => ((n * c i : ℕ) : ℤ)) = finrankIdentity (4 * H) fun i => ((c i : ℕ) : ℤ) from
          funext fun i => by
            have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
            simp only [finrankIdentity]
            push_cast
            rw [mul_comm (n : ℝ), mul_div_mul_right _ _ this]]
      rfl), fun a => by simp only [unitsEqMul_2, v]; simp [div_eq_inv_mul]⟩
  obtain ⟨t1, t2, t3Impl, -⟩ := h _ _ _ _ _ _ _ _ _ s1 s2
  rw [← hC] at t1 t2 t3Impl
  refine ⟨by simpa [s3Impl, sub_eq_add_neg] using t1 (0, ![1, 0]) (0, ![0, 1]),
    by simpa [s3Impl, Nat.cast_smul_eq_nsmul] using (t3Impl (0, ![1, 0]) n).1, (congrFun₂ hw _ _).trans_le
      (logBound_23 fun c => (s4Impl _).trans_le ?_)⟩
  have a := s1.le (fun i => ((c i : ℕ) : ℤ), ![1, 0]) 0
  have b := t2 (0, ![1, 0]) (fun i => ((c i : ℕ) : ℤ), 0) n n0 ⟨_, rfl⟩
  rw [map_zero, add_zero] at a
  rw [Prod.mk_add_mk, zero_add, add_zero, s3Impl] at b
  simpa using a.trans b

theorem valueNeZero_263 (T : intermediateFieldInProof E J θ) (nz : subgroupInProof_19 θ) {N : ℕ} (h : 0 < N) (h2 : 2 ∣ N) (P) : isAlgClosedIsLocalRing E θ N P ≠ 0 := fun e => by
  obtain ⟨K, rfl⟩ := dvd_iff_exists_eq_mul_left.1 h2
  obtain ⟨c, hc⟩ := nz P
  obtain ⟨z, d, -, k⟩ := powEqSubring T h (K • fun i => ((c i : ℕ) : ℤ))
  have := k P
  rw [finrankIdentityIdentity (pos_of_mul_pos_left h zero_le_two), e, Pi.zero_apply, mul_zero, show finrankIdentity 2 _ = mulMemOfReal c from
    funext fun i => by simp [finrankIdentity, mulMemOfReal]] at this
  exact mul_ne_zero (inrNeZero _) hc this

theorem algLeCard (h1 : PolynomialMonicCondition) {x : κ → ℂ} (h : AlgImpl x) (h0 : 0 ≤ sInfAlg x) :
    AlgImpl (rtImpl x) ∧ sInfAlg (rtImpl x) ≤ Fintype.card κ * sInfAlg x := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (xDistinct_2 h).1
  have : Nonempty κ := ⟨i⟩
  have s0 : ∏ l with x l ≠ 0, x l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l hl => (Finset.mem_filter.1 hl).2
  obtain ⟨a, b⟩ := (h1.2.1 _ x h).2 (Finset.univ.filter (x · ≠ 0)).card
  obtain ⟨c, d⟩ := (h1.1 _ _ ((∏ l with x l ≠ 0, x l) • rtImpl x) _ 0 fun Γ _ ν t _ => by
    rw [pow_zero, one_mul, powLeTotalDegree]
    refine logBound_23 fun p => ?_
    by_cases z : x p.2 = 0
    · simp [rtImpl, z]
    have m : p.2 ∈ Finset.univ.filter (x · ≠ 0) := Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩
    rw [Pi.smul_apply, smul_eq_mul, rtImpl, ← Finset.prod_erase_mul _ _ m, mul_assoc, mul_div_cancel₀ _ z, map_mul,
      map_prod, ← Finset.card_erase_add_one m, pow_succ]
    exact mul_le_mul' (Finset.prod_le_pow_card _ _ _ fun l _ => leCiSupFiniteRangeLe ν x l) (leCiSupFiniteRangeLe ν x _)).2 a
    (smul_ne_zero s0 (Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩))
  have := (h1.2.1 _ _ c).1 _ (inv_ne_zero s0)
  rw [inv_smul_smul₀ s0] at this
  rw [b, Nat.cast_zero, add_zero] at d
  exact ⟨this.1, (this.2.trans_le d).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) h0)⟩

theorem addLeTop (h1 : PolynomialMonicCondition) {x : κ → ℂ} (h : AlgImpl x) : AlgImpl ![(1 : ℂ), 1 / 2] ∧ sInfAlg ![(1 : ℂ), 1 / 2] ≤ 1 := by
  have : Nonempty κ := (Function.ne_iff.1 (xDistinct_2 h).1).nonempty
  obtain ⟨a, b⟩ := (h1.2.1 _ x h).2 0
  obtain ⟨c, d⟩ := (h1.1 _ _ ((2 : ℂ) • ![(1 : ℂ), 1 / 2]) _ 1 fun Γ _ ν t p => by
    rw [powLeTotalDegree, pow_zero, pow_one, mul_one]
    exact logBound_23 (Fin.forall_fin_two.2 ⟨by simpa [one_add_one_eq_two] using p.2 1 1, by simpa using p.1⟩)).2 a
    (smul_ne_zero two_ne_zero (Function.ne_iff.2 ⟨0, one_ne_zero⟩))
  have := (h1.2.1 _ _ c).1 _ (inv_ne_zero two_ne_zero)
  rw [inv_smul_smul₀ two_ne_zero] at this
  exact ⟨this.1, this.2.trans_le (by rwa [b, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one] at d)⟩

theorem mulEqFactorial (h0 : submoduleField) {x : κ → ℂ} {y : κ' → ℂ} (x0 : x ≠ 0) (y0Impl : y ≠ 0)
    (h : AlgImpl fun p : κ × κ' => x p.1 * y p.2) : AlgImpl x ∧ AlgImpl y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 y0Impl
  have := ((h0.1 _ _).2.1.1 h).2
  exact ⟨(h0.1 _ _).2.1.2 ⟨x0, fun a b => mul_div_mul_right (x a) (x b) hj ▸ this (a, j) (b, j)⟩,
    (h0.1 _ _).2.1.2 ⟨y0Impl, fun a b => mul_div_mul_left (y a) (y b) hi ▸ this (i, a) (i, b)⟩⟩

theorem detLogCard : SubmoduleFieldNumberFieldCondition := by
  rintro h0 h1 tr subIsSymm nz ι _ _ _ ⟨H, rfl⟩ M0
  obtain ⟨e, lc⟩ := detLog (ι := ι) tr subIsSymm
  refine ⟨e * (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)),
    fun E J θ g T q hg a0 => ?_⟩
  replace nz := nz ι E J θ g T q
  obtain ⟨c₀, s0⟩ := Function.ne_iff.1 (xDistinct_2 a0).1
  replace lc := fun P Q n n0 Γ (_ : LinearOrderedCommGroupWithZero Γ) ν t p =>
    lc T q nz (by omega) s0 P Q n n0 Γ ν t p _ _ rfl rfl
  have : Nonempty (ι → Fin (4 * H)) := ⟨c₀⟩
  have p0 : 0 ≤ sInfAlg (isAlgClosedIsLocalRing E θ (4 * H) 0) := a0.elim fun t h => ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  obtain ⟨r1, r2⟩ := algLeCard h1 a0 p0
  obtain ⟨addBound, zMod_4⟩ := addLeTop h1 a0
  obtain ⟨hboundaryEq, hideal⟩ := (h1.2.1 _ _ addBound).2 g
  obtain ⟨baseInProof_2, baseInProof_4⟩ := h1.2.2 _ _ _ _ hboundaryEq r1
  have key : ∀ {α β : Type} [Fintype α] [Fintype β] [Nonempty β] {x : α → ℂ} {y : β → ℂ} {k : ℕ},
      (∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, MatrixSubmoduleArithmeticAction ν t → dNotMemAdjoin ν x ≤ (t ^ 2 ^ Fintype.card ι *
        dNotMemAdjoin ν ![1, 1 / 2] ^ g * dNotMemAdjoin ν (rtImpl (isAlgClosedIsLocalRing E θ (4 * H) 0))) ^ k * dNotMemAdjoin ν y) → AlgImpl y → x ≠ 0 → AlgImpl x ∧ sInfAlg x ≤ sInfAlg y + k *
          (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)) * (sInfAlg (isAlgClosedIsLocalRing E θ (4 * H) 0) + 1) :=
    fun {α β} _ _ _ x y k h hy x0 => by
      obtain ⟨b1Impl, b2Impl⟩ := (h1.2.1 _ _ baseInProof_2).2 k
      obtain ⟨b3Impl, b4Impl⟩ := h1.2.2 _ _ _ _ b1Impl hy
      refine ((h1.1 _ _ x _ (2 ^ Fintype.card ι * k) fun Γ _ ν t p => ?_).2 b3Impl x0).imp_right fun b => b.trans ?_
      · rw [matrixInProof_260, powLeTotalDegree, matrixInProof_260, powLeTotalDegree, pow_mul, ← mul_assoc, ← mul_pow, ← mul_assoc]
        exact h Γ ν t p
      · rw [b4Impl, b2Impl, baseInProof_4, hideal, Nat.cast_mul, add_comm _ (sInfAlg y), add_assoc, mul_comm _ (k : ℝ), ← mul_add, mul_assoc]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ k.cast_nonneg)
        have := (mul_le_of_le_one_right g.cast_nonneg zMod_4).trans (Nat.cast_le.2 hg)
        have := mul_nonneg (add_nonneg (Fintype.card ι).cast_nonneg (2 ^ Fintype.card ι : ℕ).cast_nonneg) p0
        have := (Fintype.card (ι → Fin (4 * H))).cast_nonneg (α := ℝ)
        linarith
  have sc : ∀ {N P}, AlgImpl ((isAlgClosedIsLocalRing E θ (4 * H) 0 c₀)⁻¹ • isAlgClosedIsLocalRing E θ N P) → AlgImpl (isAlgClosedIsLocalRing E θ N P) := fun h =>
    smul_inv_smul₀ s0 (isAlgClosedIsLocalRing E θ _ _) ▸ ((h1.2.1 _ _ h).1 _ s0).1
  have sc' := fun {N P} (h : AlgImpl (isAlgClosedIsLocalRing E θ N P)) => (h1.2.1 _ _ h).1 _ (inv_ne_zero s0)
  have ne := fun {N} h h2 P => smul_ne_zero (inv_ne_zero s0) (valueNeZero_263 T nz (N := N) h h2 P)
  have powBoundInProof_3 := ne M0 (Dvd.dvd.mul_right (by norm_num) H)
  have oneLtValuation : ∀ P Q, (fun p : _ × _ => ((isAlgClosedIsLocalRing E θ (4 * H) 0 c₀)⁻¹ • isAlgClosedIsLocalRing E θ (4 * H) P) p.1 *
      ((isAlgClosedIsLocalRing E θ (4 * H) 0 c₀)⁻¹ • isAlgClosedIsLocalRing E θ (4 * H) Q) p.2) ≠ 0 := fun P Q => (Function.ne_iff.1 (powBoundInProof_3 P)).elim fun i hi =>
    (Function.ne_iff.1 (powBoundInProof_3 Q)).elim fun j hj => Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩
  have valuationIdentity_7 : ∀ {α : Type} {x : α → ℂ} (k : ℕ), x ≠ 0 → x ^ k ≠ 0 := fun k h =>
    Function.ne_iff.2 ((Function.ne_iff.1 h).imp fun i => pow_ne_zero k)
  have pr := fun P Q (a : AlgImpl (isAlgClosedIsLocalRing E θ (4 * H) P)) (b : AlgImpl (isAlgClosedIsLocalRing E θ (4 * H) Q)) => key (fun Γ _ ν t p => by
    rw [matrixInProof_260, powLeTotalDegree, matrixInProof_260]
    exact (lc P Q 1 one_pos Γ _ ν t p).1.1) ((h1.2.1 _ _ (h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1).1).2 2).1
      (oneLtValuation (P + Q) (P - Q))
  have pm := fun P Q a b => (mulEqFactorial h0 (powBoundInProof_3 _) (powBoundInProof_3 _) (pr P Q a b).1).imp sc sc
  let G : AddSubgroup (ι → ℝ) :=
    { carrier := {P | AlgImpl (isAlgClosedIsLocalRing E θ (4 * H) P)}
      zero_mem' := a0
      add_mem' := fun a b => (pm _ _ a b).1
      neg_mem' := fun {P} a => zero_sub P ▸ (pm _ _ a0 a).2 }
  refine ⟨{ G with smul_mem' := fun x P a => sc ((h0.1 _ _).2.1.2 ⟨powBoundInProof_3 _, fun i j => ?_⟩) }, fun _ => Iff.rfl,
    fun a => ((h1.1 _ _ _ _ 0 (mBound_3 fun c => ?_)).2 a0 (valueNeZero_263 T nz M0 (by omega) _)).1, fun P a => ⟨?_, fun Q b => ?_⟩⟩
  · have := G.zsmul_mem a x.num
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Rat.den_mul_eq_num, mul_smul, Nat.cast_smul_eq_nsmul] at this
    refine .of_pow (pow_pos x.den_pos 2) ?_
    rw [div_pow]
    exact ((h0.1 _ _).2.1.1 (key (fun Γ _ ν t p => by
      rw [powLeTotalDegree]
      exact (lc (x • P) 0 x.den x.den_pos Γ _ ν t p).2.1) (sc' this).1 (valuationIdentity_7 _ (powBoundInProof_3 _))).1).2 i j
  · obtain ⟨z, d, z1Impl, k⟩ := powEqSubring T M0 ((fun i => ((c i : ℕ) : ℤ)) + (4 * H) • a)
    have r := ThetaFunctions.D.subringIdentityEqOne_2 E M0 one_pos (fun i => ((c i : ℕ) : ℤ)) a
    rw [mul_one, finrankLeTotalDegree] at r
    refine ⟨_ * z, 2 * (4 * H), d, by omega, (mul_pow _ _ _).trans (by rw [r, z1Impl, mul_one]), ?_⟩
    rw [mul_assoc, ← k, finrankIdentityIdentity_3, finrankIdentityEqToSubmodule M0, isAlgClosedIsLocalRing, subringInProof_7, subringInProof_7, add_comm (toSubmoduleInProof a)]
    simp [subringIdentity, oneIdentity_19]
  · rintro _ inlInr_2 ⟨n, rfl⟩
    have := key (fun Γ _ ν t p => (lc P 0 n (pos_of_mul_pos_right inlInr_2 M0.le) Γ _ ν t p).2.2) (sc' a).1
      (ne inlInr_2 (Dvd.dvd.mul_right (by omega) n) P)
    exact ⟨sc this.1, (sc' (sc this.1)).2 ▸ (sc' a).2 ▸ this.2⟩
  · obtain ⟨c1, c2⟩ := pm P Q a b
    obtain ⟨d1, d2⟩ := h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1
    obtain ⟨d3, mulLePow⟩ := h1.2.2 _ _ _ _ (sc' c1).1 (sc' c2).1
    have valuationIdentity_8 := ((h1.2.1 _ _ d1).2 2).2
    have valueEqZero_18 := (pr P Q a b).2
    have hPrimrecGtZip := (key (fun Γ _ ν t p => by
      rw [matrixInProof_260, powLeTotalDegree, matrixInProof_260]
      exact (lc P Q 1 one_pos Γ _ ν t p).1.2) d3 (valuationIdentity_7 2 (oneLtValuation P Q))).2
    rw [valuationIdentity_8, d2, mulLePow, (sc' a).2, (sc' b).2, (sc' c1).2, (sc' c2).2, Nat.cast_ofNat] at valueEqZero_18 hPrimrecGtZip
    exact abs_le.2 ⟨by linarith, by linarith⟩

end OptimalSubvarieties.ThetaValueBounds.I
