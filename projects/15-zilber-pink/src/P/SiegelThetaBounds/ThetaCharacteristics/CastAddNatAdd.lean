import P.SiegelThetaBounds.ThetaCharacteristics.TermMulNorm
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.InrInlCondition
open Matrix Complex Filter Topology SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction SiegelModularVarieties.GaloisOrbitLemmas SiegelModularVarieties.InrInlCondition
variable {g r : ℕ}

def isHomogeneousDvdCastRingHom (g : ℕ) : (Fin g → ℂ) →ₗ[ℂ] (idealMvPowerSeries_2 g → ℂ) where
  toFun z := Sum.elim z 0
  map_add' a b := by ext (i | i) <;> simp
  map_smul' a b := by ext (i | i) <;> simp
theorem inlEqZ (z : Fin g → ℂ) : isHomogeneousDvdCastRingHom g z ∘ .inl = z := rfl
theorem inrEqZero_18 (z : Fin g → ℂ) : isHomogeneousDvdCastRingHom g z ∘ .inr = 0 := rfl
def intermediateFieldInProof (τ : Pt g) (x : idealMvPowerSeries_2 g → ℂ) (z : Fin g → ℂ) : ℂ := intermediateFieldInProof_2 τ (x + isHomogeneousDvdCastRingHom g z) * ex (-(x ∘ .inr ⬝ᵥ z) / 2)

theorem intermediateFieldEqInr (τ : Pt g) (x : idealMvPowerSeries_2 g → ℂ) (z : Fin g → ℂ) : intermediateFieldInProof τ x z = ∑' n, ex ((zeroLocusGt n - x ∘ .inr) ⬝ᵥ τ *ᵥ (zeroLocusGt n - x ∘ .inr) / 2 +
    (zeroLocusGt n - x ∘ .inr) ⬝ᵥ (x ∘ .inl + z) + x ∘ .inr ⬝ᵥ x ∘ .inl / 2) := by
  rw [intermediateFieldInProof, intermediateFieldInProof_2, ← tsum_mul_right]
  congr 1; ext n
  have e1 : (x + isHomogeneousDvdCastRingHom g z) ∘ .inl = x ∘ .inl + z := rfl
  have e2 : (x + isHomogeneousDvdCastRingHom g z) ∘ .inr = x ∘ .inr := funext fun i => add_zero _
  rw [term, e1, e2, ← addEqMul, dotProduct_add (x ∘ .inr)]
  congr 1; ring
theorem intermediateFieldIdentity_51 (τ : Pt g) (x : idealMvPowerSeries_2 g → ℂ) : intermediateFieldInProof τ x 0 = intermediateFieldInProof_2 τ x := by simp [intermediateFieldInProof, oneIdentity]
theorem intermediateFieldIdentity_6 (τ : Pt g) (x : idealMvPowerSeries_2 g → ℂ) (z : Fin g → ℂ) : intermediateFieldInProof τ (-x) (-z) = intermediateFieldInProof τ x z := by
  rw [intermediateFieldInProof, intermediateFieldInProof, map_neg, ← neg_add, equivNegEq, show (-x) ∘ Sum.inr = -(x ∘ .inr) from rfl, neg_dotProduct_neg]
theorem intermediateFieldEqSubringIdentity (τ : Pt g) (x : idealMvPowerSeries_2 g → ℂ) (z : Fin g → ℂ) (n : LtImpl g) :
    intermediateFieldInProof τ (x + zeroLocusGt n) z = ex (mvPolynomialPolynomial_3 n / 2 + subringIdentity (J (Fin g) ℤ) (zeroLocusGt n) x / 2) * intermediateFieldInProof τ x z := by
  rw [intermediateFieldInProof, intermediateFieldInProof, add_right_comm, intermediateFieldEqAevalIdentity, show ThetaGaloisAction.aevalIdentity_3 n = ex (mvPolynomialPolynomial_3 n / 2) by rw [ThetaGaloisAction.aevalIdentity_3, dotProductIsSymmEq]; rfl, mul_right_comm,
    mul_comm (intermediateFieldInProof_2 _ _), ← mul_assoc, subringIdentityIdentity_5, subringIdentityEqInl _ (isHomogeneousDvdCastRingHom g z), inlEqZ, inrEqZero_18, show (x + zeroLocusGt n) ∘ Sum.inr = x ∘ .inr + zeroLocusGt n ∘ .inr from rfl]
  simp only [← addEqMul, add_dotProduct, dotProduct_zero]
  congr 2; ring
theorem intermediateFieldSubringIdentity {τ : Pt g} (h : τ ∈ pNeEval g) {a b c d y : idealMvPowerSeries_2 g → ℂ} {p q s t w : Fin g → ℂ} (e : a + b + c + d + y + y = 0)
    (e' : p + q + s + t + w + w = 0) : 2 ^ g * (intermediateFieldInProof τ a p * intermediateFieldInProof τ b q * intermediateFieldInProof τ c s * intermediateFieldInProof τ d t) =
      ∑ m : idealMvPowerSeries_2 g → Fin 2, ex (subringIdentity (J (Fin g) ℤ) y (zeroLocusGt (relIndexIdentity m)) / 2) *
        (intermediateFieldInProof τ (a + y + (2 : ℂ)⁻¹ • zeroLocusGt (relIndexIdentity m)) (p + w) * intermediateFieldInProof τ (b + y + (2 : ℂ)⁻¹ • zeroLocusGt (relIndexIdentity m)) (q + w) *
          intermediateFieldInProof τ (c + y + (2 : ℂ)⁻¹ • zeroLocusGt (relIndexIdentity m)) (s + w) * intermediateFieldInProof τ (d + y + (2 : ℂ)⁻¹ • zeroLocusGt (relIndexIdentity m)) (t + w)) := by
  have R := cardEqSum h (a := a + isHomogeneousDvdCastRingHom g p) (b := b + isHomogeneousDvdCastRingHom g q) (c := c + isHomogeneousDvdCastRingHom g s) (d := d + isHomogeneousDvdCastRingHom g t) (y := y + isHomogeneousDvdCastRingHom g w) (by
    have := congrArg (isHomogeneousDvdCastRingHom g) e'
    simp only [map_add, map_zero] at this
    linear_combination e + this)
  have e2 : a ∘ .inr + b ∘ .inr + c ∘ .inr + d ∘ .inr + y ∘ .inr + y ∘ .inr = 0 := congrArg (· ∘ Sum.inr) e
  simp only [intermediateFieldInProof]
  refine Eq.trans (by ring) ((congrArg (· * (ex (-(a ∘ .inr ⬝ᵥ p) / 2) * ex (-(b ∘ .inr ⬝ᵥ q) / 2) * ex (-(c ∘ .inr ⬝ᵥ s) / 2) *
    ex (-(d ∘ .inr ⬝ᵥ t) / 2))) R).trans ((Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun m _ => ?_)))
  generalize zeroLocusGt (relIndexIdentity m) = μ
  have u : ∀ x z, x + y + (2 : ℂ)⁻¹ • μ + isHomogeneousDvdCastRingHom g (z + w) = x + isHomogeneousDvdCastRingHom g z + (y + isHomogeneousDvdCastRingHom g w) + (2 : ℂ)⁻¹ • μ := fun x z => by
    rw [map_add]; abel
  have x2Impl : ∀ x : idealMvPowerSeries_2 g → ℂ, (x + y + (2 : ℂ)⁻¹ • μ) ∘ .inr = x ∘ .inr + y ∘ .inr + (2 : ℂ)⁻¹ • μ ∘ .inr := fun _ => rfl
  have r1 := addIdentity_565 e2 e'
  have zMod_4 := congrArg (μ ∘ .inr ⬝ᵥ ·) e'
  rw [u, u, u, u, mul_mul_mul_comm (intermediateFieldInProof_2 _ _), mul_mul_mul_comm (_ * intermediateFieldInProof_2 _ _), mul_mul_mul_comm (_ * intermediateFieldInProof_2 _ _), mul_right_comm,
    ← mul_assoc (ex (subringIdentity _ y _ / 2)), mul_right_comm (ex (subringIdentity _ y _ / 2))]
  simp only [← addEqMul, x2Impl, subringIdentityIdentity_7, subringIdentityEqInl (isHomogeneousDvdCastRingHom g w), add_dotProduct _ (_ • _), smul_dotProduct, dotProduct_add (μ ∘ .inr), inlEqZ, inrEqZero_18,
    zero_dotProduct, dotProduct_zero, dotProduct_comm w, smul_eq_mul] at zMod_4 ⊢
  congr 2
  linear_combination r1 / 2 + zMod_4 / 4
theorem intermediateFieldNeZero_8 {τ : Pt g} (hτ : τ ∈ pNeEval g) (x : idealMvPowerSeries_2 g → ℂ) (z : Fin g → ℂ) : ∃ m, intermediateFieldInProof τ (x + (2 : ℂ)⁻¹ • zeroLocusGt m) z ≠ 0 := by
  by_contra! z0
  replace z0 : ∀ m, intermediateFieldInProof_2 τ (x + isHomogeneousDvdCastRingHom g z + (2 : ℂ)⁻¹ • zeroLocusGt m) = 0 := fun m =>
    add_right_comm x _ _ ▸ (mul_eq_zero.1 (z0 m)).resolve_right (valueNeZero _)
  generalize x + isHomogeneousDvdCastRingHom g z = x at z0
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (intermediateFieldNeZero_7 hτ)
  replace hp : intermediateFieldInProof_2 τ p ≠ 0 := hp
  have analyticAtGtPolynomial := fun p => ((intermediateFieldInProof_46 hτ).2 p (-(x + x))).differentiableOn.analyticOnNhd isOpen_univ
  rcases (analyticAtGtPolynomial (x + x + p)).eq_zero_or_eq_zero_of_mul_eq_zero (analyticAtGtPolynomial p) (fun t _ => by
    have := cardEqSum hτ (a := x + x + p + t • -(x + x)) (b := p + t • -(x + x)) (c := p) (d := -p)
      (y := -(x + (p + t • -(x + x)))) (by abel)
    rw [show x + x + p + t • -(x + x) + -(x + (p + t • -(x + x))) = x by abel] at this
    simpa only [z0, equivNegEq, zero_mul, mul_zero, Finset.sum_const_zero, mul_eq_zero, hp, or_false,
      pow_ne_zero g (two_ne_zero' ℂ), false_or] using this) isPreconnected_univ with w | w
  · exact hp (by simpa only [one_smul, add_neg_cancel_comm] using w 1 trivial)
  · exact hp (by simpa using w 0 trivial)
theorem differentiableGtIntermediateField {τ : Pt g} (h : τ ∈ pNeEval g) (x : idealMvPowerSeries_2 g → ℂ) (z v : Fin g → ℂ) :
    Differentiable ℂ fun s : ℂ => intermediateFieldInProof τ x (z + s • v) := by
  simp only [intermediateFieldInProof, map_add, map_smul, ← add_assoc, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact ((intermediateFieldInProof_46 h).2 _ _).mul (by fun_prop)

theorem powEqMul_19 (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [← zpow_natCast, ← powEqMul_4, Int.cast_natCast]
theorem pNeNatDegree {M : ℕ} (h : 0 < M) (k : ℤ) : ∃ n : ℕ, ex (1 / (8 * M ^ 2)) ^ n = ex (k / (2 * M)) := by
  obtain ⟨n, s, e⟩ : ∃ (n : ℕ) (s : ℤ), n = k + 2 * M * s := ⟨(k % (2 * M)).toNat, -(k / (2 * M)), by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; ring⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨4 * M * n, (powEqMul_19 _ _).trans (mulOneMulRightCancelEq s ?_)⟩
  have e := congrArg (Int.cast : ℤ → ℂ) e
  push_cast at e ⊢
  rw [e]; field_simp; ring
def subringInProof_20 {M : ℕ} (c : toLexInProof g M) : LtImpl g := fun i => ((c i : ℕ) : ℤ)
def addBoundGt (M : ℕ) (τ : Pt g) (a : LtImpl g) : (Fin g → ℂ) → ℂ := intermediateFieldInProof τ ((M : ℂ)⁻¹ • zeroLocusGt a)
theorem mapNegSmulNegEq (M : ℕ) (τ : Pt g) (a : LtImpl g) (z : Fin g → ℂ) : addBoundGt M τ (-a) (-z) = addBoundGt M τ a z := by
  rw [addBoundGt, addBoundGt, map_neg, smul_neg, intermediateFieldIdentity_6]
theorem subringEqSpanBound {M : ℕ} (τ : Pt g) (c : toLexInProof g M) : addBoundGt M τ (subringInProof_20 c) 0 = spanBound M τ c :=
  (intermediateFieldIdentity_51 _ _).trans ((divEqInvMulAevalIdentityGt τ (subringInProof_20 c) M).symm.trans (by simp [spanBound, subringInProof_20]))
theorem polynomialIdentity {M : ℕ} (h : 0 < M) (a : LtImpl g) : ∃ (c : toLexInProof g M) (k : ℤ), (∀ i, (M : ℤ) ∣ a i - subringInProof_20 c i) ∧
    ∀ τ z, addBoundGt M τ a z = ex (k / (2 * M)) * addBoundGt M τ (subringInProof_20 c) z := by
  have m0 : (0 : ℤ) < M := Int.natCast_pos.2 h
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  obtain ⟨c, n, rfl⟩ : ∃ (c : toLexInProof g M) (n : LtImpl g), a = subringInProof_20 c + (M : ℤ) • n :=
    ⟨fun i => ⟨(a i % M).toNat, (Int.toNat_lt (Int.emod_nonneg _ m0.ne')).2 (Int.emod_lt_of_pos _ m0)⟩, fun i => a i / M,
      funext fun i => (Int.emod_add_mul_ediv _ _).symm.trans
        (congrArg (· + _) (Int.toNat_of_nonneg (Int.emod_nonneg _ m0.ne')).symm)⟩
  refine ⟨c, M * mvPolynomialPolynomial_3 n + aevalIdentity_2 n (subringInProof_20 c), fun i => ⟨n i, add_sub_cancel_left _ _⟩, fun τ z => ?_⟩
  rw [addBoundGt, addBoundGt, map_add, matrixMatrixEq_2, smul_add, Int.cast_natCast, inv_smul_smul₀ this, intermediateFieldEqSubringIdentity, subringIdentityIdentity_2, aevalIdentityIdentity_28]
  congr 2; push_cast; field_simp
theorem mulMemOfReal {h : ℕ} (h0 : 0 < h) {κ : Type} (a m : κ → ℤ) :
    (((2 * h : ℕ) : ℂ))⁻¹ • zeroLocusGt (a + (h : ℤ) • m) = (((2 * h : ℕ) : ℂ))⁻¹ • zeroLocusGt a + (2 : ℂ)⁻¹ • zeroLocusGt m := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  rw [map_add, matrixMatrixEq_2, smul_add, smul_smul]; congr 2; push_cast; field_simp
theorem idealInclusion {M : ℕ} (h4 : 4 ∣ M) (h : 0 < M) {τ : Pt g} (hτ : τ ∈ pNeEval g) (a : LtImpl g) :
    ∃ p : toLexInProof g M, spanBound M τ p ≠ 0 ∧ ∀ i, 2 ∣ a i + subringInProof_20 p i := by
  obtain ⟨q, rfl⟩ : ∃ q, M = 2 * (2 * q) := h4.imp fun _ e => by omega
  obtain ⟨m, hm⟩ := intermediateFieldNeZero_8 hτ ((((2 * (2 * q) : ℕ) : ℂ))⁻¹ • zeroLocusGt a) 0
  rw [← mulMemOfReal (by omega)] at hm
  obtain ⟨p, k, d, e⟩ := polynomialIdentity h (a + ((2 * q : ℕ) : ℤ) • m)
  refine ⟨p, subringEqSpanBound τ p ▸ right_ne_zero_of_mul ((e τ 0).symm.trans_ne hm), fun i => ?_⟩
  obtain ⟨t, ht⟩ := d i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht
  push_cast at ht
  exact ⟨2 * q * t - q * m i + subringInProof_20 p i, by linear_combination ht⟩
theorem cardInProof_30 {M : ℕ} (h2 : 2 ∣ M) (h : 0 < M) {a b c d s : LtImpl g} (e : a + b + c + d = s + s) :
    ∃ (n : (idealMvPowerSeries_2 g → Fin 2) → ℕ) (p : (idealMvPowerSeries_2 g → Fin 2) → Fin 4 → toLexInProof g M), ∀ τ ∈ pNeEval g, ∀ x y z u w, x + y + z + u + w + w = 0 →
      2 ^ g * (addBoundGt M τ a x * addBoundGt M τ b y * addBoundGt M τ c z * addBoundGt M τ d u) = ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
        (addBoundGt M τ (subringInProof_20 (p η 0)) (-(z + w)) * addBoundGt M τ (subringInProof_20 (p η 1)) (-(u + w)) * addBoundGt M τ (subringInProof_20 (p η 2)) (x + w) *
          addBoundGt M τ (subringInProof_20 (p η 3)) (-(y + w))) := by
  obtain ⟨q, rfl⟩ := h2
  choose C k _ H using polynomialIdentity (g := g) h
  choose N hN using pNeNatDegree h
  let f : LtImpl g → (idealMvPowerSeries_2 g → Fin 2) → LtImpl g := fun a η => a + -s + (q : ℤ) • relIndexIdentity η
  refine ⟨fun η => N (aevalIdentity_2 (-s) (relIndexIdentity η) + k (f a η) + k (-f b η) + k (-f c η) + k (-f d η)),
    fun η => ![C (-f c η), C (-f d η), C (f a η), C (-f b η)], fun τ hτ x y z u w e' => ?_⟩
  refine (intermediateFieldSubringIdentity hτ (y := (((2 * q : ℕ) : ℂ))⁻¹ • zeroLocusGt (-s)) (by
    simp only [← smul_add, ← map_add]; rw [e]; simp) e').trans (Finset.sum_congr rfl fun η _ => ?_)
  simp only [← smul_add, ← map_add, ← mulMemOfReal (show 0 < q by omega)]
  change _ * (addBoundGt _ τ (f a η) _ * addBoundGt _ τ (f b η) _ * addBoundGt _ τ (f c η) _ * addBoundGt _ τ (f d η) _) = _ * (addBoundGt _ τ (subringInProof_20 (C (-f c η))) _ *
    addBoundGt _ τ (subringInProof_20 (C (-f d η))) _ * addBoundGt _ τ (subringInProof_20 (C (f a η))) _ * addBoundGt _ τ (subringInProof_20 (C (-f b η))) _)
  rw [← mapNegSmulNegEq _ _ (f b η), ← mapNegSmulNegEq _ _ (f c η), ← mapNegSmulNegEq _ _ (f d η), H (f a η), H (-f b η), H (-f c η), H (-f d η), hN,
    subringIdentityIdentity, aevalIdentityIdentity_28]
  simp only [Int.cast_add, add_div, addEqMul]
  rw [inv_mul_eq_div, div_div, mul_comm _ (2 : ℂ)]
  ring

abbrev pPImpl {R : Type} (Y : idealMvPowerSeries_2 (g + r) → R) : idealMvPowerSeries_2 g → R := Y ∘ Sum.map (Fin.castAdd r) (Fin.castAdd r)
abbrev equivPerm_2 {R : Type} (Y : idealMvPowerSeries_2 (g + r) → R) : Fin r → R := (Y ∘ .inl) ∘ Fin.natAdd g
abbrev evalGtIdentity {R : Type} (Y : idealMvPowerSeries_2 (g + r) → R) : Fin r → R := (Y ∘ .inr) ∘ Fin.natAdd g
theorem castAddIdentity_18 (u v : Fin (g + r) → ℂ) :
    u ⬝ᵥ v = u ∘ Fin.castAdd r ⬝ᵥ v ∘ Fin.castAdd r + u ∘ Fin.natAdd g ⬝ᵥ v ∘ Fin.natAdd g := Fin.sum_univ_add _
theorem subringIdentityIdentity_227 (X Y : idealMvPowerSeries_2 (g + r) → ℂ) :
    subringIdentity (J _ ℤ) X Y = subringIdentity (J _ ℤ) (pPImpl X) (pPImpl Y) + (evalGtIdentity X ⬝ᵥ equivPerm_2 Y - equivPerm_2 X ⬝ᵥ evalGtIdentity Y) := by
  rw [subringIdentityEqInl, subringIdentityEqInl, castAddIdentity_18, castAddIdentity_18]
  change -(pPImpl X ∘ .inl ⬝ᵥ pPImpl Y ∘ .inr + _) + (pPImpl X ∘ .inr ⬝ᵥ pPImpl Y ∘ .inl + _) = _
  ring
def intermediateFieldSubmatrix (T : Pt (g + r)) (Y : idealMvPowerSeries_2 (g + r) → ℂ) : ℂ :=
  intermediateFieldInProof (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (pPImpl Y) (-(T.submatrix (Fin.castAdd r) (Fin.natAdd g) *ᵥ evalGtIdentity Y)) *
    ex (evalGtIdentity Y ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ evalGtIdentity Y - equivPerm_2 Y) / 2)
theorem inlIdentity_76 {T : Pt (g + r)} (h : T.IsSymm) (Y : idealMvPowerSeries_2 (g + r) → ℂ) (U : (Fin g → ℤ) → Fin (g + r) → ℂ)
    (h1 : ∀ n, U n ∘ Fin.castAdd r = zeroLocusGt n - pPImpl Y ∘ .inr) (h2 : ∀ n, U n ∘ Fin.natAdd g = -evalGtIdentity Y) :
    intermediateFieldSubmatrix T Y = ∑' n, ex (U n ⬝ᵥ T *ᵥ U n / 2 + U n ⬝ᵥ Y ∘ .inl + Y ∘ .inr ⬝ᵥ Y ∘ .inl / 2) := by
  rw [intermediateFieldSubmatrix, intermediateFieldEqInr, ← tsum_mul_right]
  congr 1; ext n
  have a : ∀ {k : ℕ} (f : Fin k → _), (T *ᵥ U n) ∘ f = T.submatrix f (Fin.castAdd r) *ᵥ U n ∘ Fin.castAdd r +
      T.submatrix f (Fin.natAdd g) *ᵥ U n ∘ Fin.natAdd g := fun f => funext fun i => castAddIdentity_18 _ _
  have b : T.submatrix (Fin.natAdd g) (Fin.castAdd r) = (T.submatrix (Fin.castAdd r) (Fin.natAdd g))ᵀ := by
    rw [transpose_submatrix, h.eq]
  rw [← addEqMul, castAddIdentity_18 (U n), castAddIdentity_18 (U n), castAddIdentity_18 (Y ∘ .inr), a, a, b, h1, h2, mulVec_transpose]
  change ex _ = ex (_ + (_ ⬝ᵥ pPImpl Y ∘ .inl + _) + (pPImpl Y ∘ .inr ⬝ᵥ pPImpl Y ∘ .inl + _) / 2)
  generalize zeroLocusGt n - pPImpl Y ∘ .inr = u
  simp only [dotProduct_add, dotProduct_sub, mulVec_neg, dotProduct_neg, neg_dotProduct, dotProduct_comm _ (u ᵥ* _),
    ← dotProduct_mulVec]
  congr 1; ring
theorem equivPermMulVecNegEq (T : Pt (g + r)) (Y : idealMvPowerSeries_2 (g + r) → ℂ) : intermediateFieldSubmatrix T (-Y) = intermediateFieldSubmatrix T Y := by
  rw [intermediateFieldSubmatrix, intermediateFieldSubmatrix, show pPImpl (-Y) = -pPImpl Y from rfl, show evalGtIdentity (-Y) = -evalGtIdentity Y from rfl, show equivPerm_2 (-Y) = -equivPerm_2 Y from rfl, mulVec_neg,
    mulVec_neg, intermediateFieldIdentity_6, ← neg_sub', neg_dotProduct_neg]
theorem intermediateFieldIdentity_22 (T : Pt (g + r)) {Y : idealMvPowerSeries_2 (g + r) → ℂ} (h : evalGtIdentity Y = 0) :
    intermediateFieldSubmatrix T Y = intermediateFieldInProof_2 (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (pPImpl Y) := by
  simp [intermediateFieldSubmatrix, h, intermediateFieldIdentity_51, oneIdentity]
theorem addEqSubringIdentity (T : Pt (g + r)) (Y : idealMvPowerSeries_2 (g + r) → ℂ) {D : idealMvPowerSeries_2 (g + r) → ℂ} {n : LtImpl g} (h1 : pPImpl D = zeroLocusGt n) (h2 : evalGtIdentity D = 0) :
    intermediateFieldSubmatrix T (Y + D) = ex (mvPolynomialPolynomial_3 n / 2 + subringIdentity (J _ ℤ) D Y / 2) * intermediateFieldSubmatrix T Y := by
  rw [intermediateFieldSubmatrix, intermediateFieldSubmatrix, show pPImpl (Y + D) = pPImpl Y + pPImpl D from rfl, show evalGtIdentity (Y + D) = evalGtIdentity Y + evalGtIdentity D from rfl,
    show equivPerm_2 (Y + D) = equivPerm_2 Y + equivPerm_2 D from rfl, subringIdentityIdentity_227, h1, h2, add_zero, intermediateFieldEqSubringIdentity, mul_right_comm, mul_comm (intermediateFieldInProof _ _ _), ← mul_assoc]
  simp only [← addEqMul, dotProduct_add, dotProduct_sub, zero_dotProduct, dotProduct_comm (equivPerm_2 D)]
  congr 2; ring
section
variable {T : Pt (g + r)} (h : T.submatrix (Fin.castAdd r) (Fin.castAdd r) ∈ pNeEval g) {H : LtImpl g → idealMvPowerSeries_2 (g + r) → ℂ}
  (h1 : ∀ m, pPImpl (H m) = zeroLocusGt m) (h2 : ∀ m, evalGtIdentity (H m) = 0) (h3 : ∀ m, equivPerm_2 (H m) = 0)
include h1 h2 h3
theorem addEqIntermediateField_2 (Y : idealMvPowerSeries_2 (g + r) → ℂ) (m : LtImpl g) : intermediateFieldSubmatrix T (Y + (2 : ℂ)⁻¹ • H m) =
    intermediateFieldInProof (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (pPImpl Y + (2 : ℂ)⁻¹ • zeroLocusGt m)
      (-(T.submatrix (Fin.castAdd r) (Fin.natAdd g) *ᵥ evalGtIdentity Y)) *
    ex (evalGtIdentity Y ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ evalGtIdentity Y - equivPerm_2 Y) / 2) := by
  rw [intermediateFieldSubmatrix, show pPImpl (Y + (2 : ℂ)⁻¹ • H m) = pPImpl Y + (2 : ℂ)⁻¹ • pPImpl (H m) from rfl,
    show evalGtIdentity (Y + (2 : ℂ)⁻¹ • H m) = evalGtIdentity Y + (2 : ℂ)⁻¹ • evalGtIdentity (H m) from rfl,
    show equivPerm_2 (Y + (2 : ℂ)⁻¹ • H m) = equivPerm_2 Y + (2 : ℂ)⁻¹ • equivPerm_2 (H m) from rfl, h1, h2, h3, smul_zero, add_zero, add_zero]
include h
theorem addNeZero_7 (Y : idealMvPowerSeries_2 (g + r) → ℂ) : ∃ m, intermediateFieldSubmatrix T (Y + (2 : ℂ)⁻¹ • H m) ≠ 0 :=
  (intermediateFieldNeZero_8 h _ _).imp fun m a => (addEqIntermediateField_2 h1 h2 h3 Y m).trans_ne (mul_ne_zero a (valueNeZero _))
theorem subringIdentity_23 {a b c d y : idealMvPowerSeries_2 (g + r) → ℂ} (e : a + b + c + d + y + y = 0) :
    2 ^ g * (intermediateFieldSubmatrix T a * intermediateFieldSubmatrix T b * intermediateFieldSubmatrix T c * intermediateFieldSubmatrix T d) = ∑ m : idealMvPowerSeries_2 g → Fin 2, ex (subringIdentity (J _ ℤ) y (H (relIndexIdentity m)) / 2) *
      (intermediateFieldSubmatrix T (a + y + (2 : ℂ)⁻¹ • H (relIndexIdentity m)) * intermediateFieldSubmatrix T (b + y + (2 : ℂ)⁻¹ • H (relIndexIdentity m)) * intermediateFieldSubmatrix T (c + y + (2 : ℂ)⁻¹ • H (relIndexIdentity m)) *
        intermediateFieldSubmatrix T (d + y + (2 : ℂ)⁻¹ • H (relIndexIdentity m))) := by
  have e1 : pPImpl a + pPImpl b + pPImpl c + pPImpl d + pPImpl y + pPImpl y = 0 := congrArg pPImpl e
  have e2 : evalGtIdentity a + evalGtIdentity b + evalGtIdentity c + evalGtIdentity d + evalGtIdentity y + evalGtIdentity y = 0 := congrArg evalGtIdentity e
  have e3Impl : equivPerm_2 a + equivPerm_2 b + equivPerm_2 c + equivPerm_2 d + equivPerm_2 y + equivPerm_2 y = 0 := congrArg equivPerm_2 e
  have x1 : ∀ x, pPImpl (x + y) = pPImpl x + pPImpl y := fun _ => rfl
  have x2Impl : ∀ x, evalGtIdentity (x + y) = evalGtIdentity x + evalGtIdentity y := fun _ => rfl
  have powBoundInProof_2 : ∀ x, equivPerm_2 (x + y) = equivPerm_2 x + equivPerm_2 y := fun _ => rfl
  simp only [addEqIntermediateField_2 h1 h2 h3, subringIdentityIdentity_227, h1, h2, h3, dotProduct_zero, sub_zero, add_zero, x1, x2Impl, powBoundInProof_2, mulVec_add, neg_add,
    add_sub_add_comm]
  simp only [intermediateFieldSubmatrix]
  generalize T.submatrix (Fin.castAdd r) (Fin.natAdd g) = Z, T.submatrix (Fin.natAdd g) (Fin.natAdd g) = W
  have z := congrArg (Z *ᵥ ·) e2
  have w := congrArg (W *ᵥ ·) e2
  simp only [mulVec_add, mulVec_zero] at z w
  have R := intermediateFieldSubringIdentity h e1 (p := -(Z *ᵥ evalGtIdentity a)) (q := -(Z *ᵥ evalGtIdentity b)) (s := -(Z *ᵥ evalGtIdentity c)) (t := -(Z *ᵥ evalGtIdentity d)) (w := -(Z *ᵥ evalGtIdentity y))
    (by linear_combination -z)
  have q := congrArg (fun t => ex (t / 2)) (addIdentity_565 e2 (a' := W *ᵥ evalGtIdentity a - equivPerm_2 a) (b' := W *ᵥ evalGtIdentity b - equivPerm_2 b) (c' := W *ᵥ evalGtIdentity c - equivPerm_2 c)
    (d' := W *ᵥ evalGtIdentity d - equivPerm_2 d) (p' := W *ᵥ evalGtIdentity y - equivPerm_2 y) (by linear_combination w - e3Impl))
  simp only [add_div, addEqMul] at q
  refine Eq.trans (by ring) ((congrArg₂ (· * ·) R q.symm).trans ((Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun m _ => by ring)))
end

end OptimalSubvarieties.InrInlCondition
