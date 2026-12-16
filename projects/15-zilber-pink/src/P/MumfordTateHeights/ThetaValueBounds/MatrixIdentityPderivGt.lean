import P.MumfordTateHeights.ThetaValueBounds.SymplecticCoordinateSplitting

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds
open OptimalSubvarieties.ThetaGaloisOrbits (sInfAlg AlgImpl rtImpl isAlgClosedIsLocalRing FinrankIdentitySubringIdentity submoduleField)
open ThetaFunctions (subringIdentity toSubmoduleInProof finrankIdentity subringInProof_7)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem algInProof_2 (h0 : submoduleField) {κ : Type} [Fintype κ] {k : ThetaGaloisOrbits.snocLast} [FiniteDimensional ℚ k] {x : κ → ℂ} (h : SubmoduleMatrixCondition k x) (ne : x ≠ 0) :
    AlgImpl (rtImpl x) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  exact (h0.1 _ _).2.1.2 ⟨Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩, fun a b => IntermediateField.isAlgebraic_iff.1
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, div_mem (h _ _) (h _ _)⟩ : k))⟩

theorem algBound (h0 : submoduleField) (h1 : PolynomialMonicCondition) {κ κ' : Type} [Fintype κ] [Fintype κ'] {k : ThetaGaloisOrbits.snocLast} [FiniteDimensional ℚ k] {x : κ → ℂ}
    (h : SubmoduleMatrixCondition k x) {y : κ' → ℂ} (ne : y ≠ 0) (f : κ' → κ) {s : ℂ} (s0 : s ≠ 0) (e : ∀ i, x (f i) = y i * s) :
    AlgImpl y ∧ sInfAlg y ≤ sInfAlg (rtImpl x) ∧ SubmoduleMatrixCondition k y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  have r : ∀ a b, y a / y b = rtImpl x (f a, f b) := fun a b => by rw [rtImpl, e, e, mul_div_mul_right _ _ s0]
  have a := (h1.1 _ _ ((y i)⁻¹ • y) _ 0 (mBound_3 fun a => ⟨1, 1, (f a, f i), one_ne_zero, one_pow 1, by
    rw [← r, one_mul, div_eq_inv_mul]; rfl⟩)).2 (algInProof_2 h0 h (Function.ne_iff.2 ⟨f i, e i ▸ mul_ne_zero hi s0⟩))
    (smul_ne_zero (inv_ne_zero hi) ne)
  have b := (h1.2.1 _ _ a.1).1 _ hi
  rw [smul_inv_smul₀ hi] at b
  exact ⟨b.1, b.2.trans_le (by simpa using a.2), fun a b => r a b ▸ h _ _⟩

theorem finiteDimensionalLeFinrank_5 {I : Type} [Fintype I] (k : ThetaGaloisOrbits.snocLast) [FiniteDimensional ℚ k] {P : I → ThetaGaloisOrbits.snocLast → Prop} {b : ℕ}
    (h : ∀ i, ∃ K : ThetaGaloisOrbits.snocLast, FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ b ∧ ∀ K', K ≤ K' → P i K') :
    ∃ K : ThetaGaloisOrbits.snocLast, FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * b ^ Fintype.card I ∧ ∀ i, P i K := by
  classical
  choose K f d h using h
  suffices H : ∀ s : Finset I, ∃ L : ThetaGaloisOrbits.snocLast, FiniteDimensional ℚ L ∧ k ≤ L ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ k * b ^ s.card ∧ ∀ i ∈ s, K i ≤ L from
    (H Finset.univ).imp fun L H => ⟨H.1, H.2.1, H.2.2.1, fun i => h i L (H.2.2.2 i (Finset.mem_univ i))⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨k, inferInstance, le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨L, _, l1, l2Impl, expLeNorm⟩ := ih
    refine ⟨L ⊔ K a, inferInstance, le_sup_of_le_left l1, (IntermediateField.finrank_sup_le _ _).trans ?_,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨le_sup_right, fun i hi => le_sup_of_le_left (expLeNorm i hi)⟩⟩
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul l2Impl (d a)

theorem neIffNumberField (h0 : submoduleField) (f3Impl : ThetaFunctions.hscalarImpl) {M : ℕ} {k : ThetaGaloisOrbits.snocLast} {τ : Pt g} (hk : subalgebraInProof M k τ) (ne : spanBound M τ ≠ 0) {X : ℝ}
    (d : Module.finrank ℚ k ≤ X) (h : sInfAlg (spanBound M τ) ≤ X) : DerivationMvPolynomialCondition M k τ (X * X) := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 ne
  have := hk.2.1
  have : NumberField k := {}
  have y0Impl : (fun i => (⟨_, hk.2.2.2 c i⟩ : k)) ≠ 0 := fun h => div_ne_zero hc hc (congrArg Subtype.val (congrFun h c))
  obtain ⟨s, s0, hs⟩ := f3Impl k _ _ y0Impl
  have d0 : (0 : ℝ) < Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  rw [((h0.1 _ _).1 _ ⟨k, this, _, _, hc, y0Impl, fun i => (mul_div_cancel₀ _ hc).symm, (div_mul_cancel₀ _ d0.ne').symm⟩).1,
    div_le_iff₀ d0] at h
  refine ⟨mul_self_nonneg X, s / spanBound M τ c, div_ne_zero (fun h => s0 (Subtype.ext h)) hc, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨mul_mem s.2 (hk.2.2.2 c i), (hs i).1.map (k.val.restrictScalars ℤ), fun σ =>
    ((hs i).2 (σ.toRingHom.comp k.val.toRingHom)).trans (Real.exp_le_exp.2 (h.trans (by gcongr; linarith)))⟩

theorem subIffLeExp {M : ℕ} (M0 : 0 < M) {τ : Pt g} {C t : ℝ} (h : ∀ y, Real.exp (-t) ≤ ‖ringHomBound M τ y‖ ∧ ‖ringHomBound M τ y‖ ≤ C) (P x) :
    ∃ a, ‖MumfordTateBounds.intermediateFieldInProof_9 τ x‖ ≤ Real.exp (C + t) * ‖isAlgClosedIsLocalRing (-J (Fin g) ℤ) (MumfordTateBounds.intermediateFieldInProof_9 τ) M P a‖ := by
  have : Nonempty (Fin M) := ⟨⟨0, M0⟩⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ringHomBound M τ P a‖
  have a1 := (h P).1.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ha)
  have a2 := (norm_le_pi_norm _ fun _ => ⟨0, M0⟩).trans (h x).2
  rw [univIdentity_5] at a1 a2
  rw [isAlgClosedIsLocalRing, show (fun _ => ((⟨0, M0⟩ : Fin M) : ℕ) : idealMvPowerSeries_2 g → ℤ) = 0 from rfl, depEqAlgHom] at a2
  refine ⟨a, a2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left a1 (Real.exp_pos _).le))⟩
  rw [← Real.exp_add, add_neg_cancel_right]
  linarith [Real.add_one_le_exp C]

theorem inlIdentityIdentity_11 (v : OptimalSubvarieties.subringInProof_9 g r ℝ) (j : Fin r) : (v *ᵥ fun i => (inlIdentity (some ⟨(j, j), le_rfl⟩) i : ℝ)) = vᵀ j :=
  funext fun i => by simp [inlIdentity, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]

theorem wordInProof {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {X Y : ℕ} (h : SubmoduleSpanCondition U X) (le : X ≤ Y) : SubmoduleSpanCondition U Y :=
  h.trans (Submodule.span_mono fun _ h => ⟨h.1, h.2.imp fun _ h => ⟨fun i j => (h.1 i j).trans (by exact_mod_cast le), h.2⟩⟩)

theorem matrixIdentityPderivGt_2 : ExtSubmoduleFieldCondition_3 := by
  intro ⟨f, f3Impl, _, matrixIdentity_5, _, b, _⟩ h0 h1 n1 grpOverEqSpan detEqFromCols pt dg pderivGt mvPolynomialSubring gp c1 g c c0
  refine impInProof (dvdMulRightDvdMulLeftGt (dvdMulRightDvdMulLeftGt (mvPolynomialSubring g c c0) (gp g)) (dvdMulRightDvdMulLeftGt (b.2.2.1 g c c0) (f.frameInProof_26 g c c0))) ?_
  rintro M M0 ⟨⟨⟨e₁, mvPolynomialSubring⟩, C, gp⟩, ⟨C₀, C0, lo⟩, modelInProof, -⟩ r
  obtain ⟨m, e₂, detEqFromCols⟩ := detEqFromCols (idealMvPowerSeries_2 g)
  obtain ⟨e₃, dg⟩ := dg (idealMvPowerSeries_2 g)
  obtain ⟨e₄, pderivGt⟩ := pderivGt (idealMvPowerSeries_2 g) M (m * r) modelInProof M0
  obtain ⟨e₅, c1⟩ := c1 g r m
  obtain ⟨c₁, n1⟩ := n1 (idealMvPowerSeries_2 g) M modelInProof M0
  obtain ⟨A₀, hA⟩ := exists_nat_ge (max C₀ c₁)
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (x + x * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, δ = fun x => (p x + 2) ^ e₂ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, β = fun x => 2 * (2 * δ x ^ 2 * M) ^ 2 * (C * x ^ 2) * (2 * δ x ^ 2 * M + 2) ^ e₃ *
    (2 * δ x ^ 2 * M + 2) ^ e₃ := ⟨_, rfl⟩
  obtain ⟨Z, hZImpl⟩ : ∃ Z : ℕ → ℕ, Z = fun x => C * x ^ 2 * β x ^ Fintype.card (Fin (m * r)) + p x + 2 * (x + A₀ * (x + 1)) +
    (2 * δ x) ^ (2 * Fintype.card (idealMvPowerSeries_2 g)) + A₀ * (2 + p x) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : HFCondition fun x => ((Z x + 2) ^ e₄ + δ x + 2) ^ e₅ + p x := by subst hZImpl hβ hδ hp; fun_prop
  refine ⟨e, fun T k X ⟨hT, hr, hvImpl, _⟩ ⟨_, fkImpl, aevalIdentity_14, rk, dX, hX⟩ => ?_⟩
  replace hp := congrFun hp X
  replace hδ := congrFun hδ X
  replace hβ := congrFun hβ X
  replace hZImpl := congrFun hZImpl X
  replace he := he X
  beta_reduce at hp hδ hβ hZImpl he
  generalize p X = p at *
  generalize δ X = δ at *
  generalize β X = β at *
  generalize Z X = Z at *
  have prodEqMul : 2 ∣ M := Dvd.dvd.trans ⟨2, rfl⟩ modelInProof
  have d := frameSubmonoid f g
  have co := ((b.2.1 g r).1 T hT).2.2.2 M
  have ne := fun N inlInr_2 n2Impl y => univIdentity_5 N _ y ▸ (b.1 g N inlInr_2 n2Impl _ hr.1).1 y
  simp only [univIdentity_5] at co
  have z0 : ∀ v : OptimalSubvarieties.subringInProof_9 g r ℝ, v *ᵥ toSubmoduleInProof 0 = 0 := fun v => by simp [show toSubmoduleInProof (0 : Fin r → ℤ) = 0 from funext fun _ => Int.cast_zero]
  have z1Impl : ∀ (v : OptimalSubvarieties.subringInProof_9 g r ℝ) j, v *ᵥ toSubmoduleInProof (Pi.single j 1) = vᵀ j := fun v j => funext fun i => by
    simp [mulVec, dotProduct, toSubmoduleInProof, Pi.single_apply]
  have nu : spanBound M (rankLeMinpoly T) = isAlgClosedIsLocalRing (-J (Fin g) ℤ) (MumfordTateBounds.intermediateFieldInProof_9 (rankLeMinpoly T)) M 0 := funext fun a => by
    rw [spanBoundEqFinrankIdentity (frameSubmonoid f) hr.1]
    simp [isAlgClosedIsLocalRing, subringInProof_7, subringIdentity, oneIdentity_19]
  have s0 := algBound h0 h1 rk (ne M M0 prodEqMul 0) (fun a => (none, a)) one_ne_zero fun a => by rw [(co (none, a)).2, nu, mul_one]
  have coeffEqConstantCoeff_2 := fun j a => (co (some ⟨(j, j), le_rfl⟩, a)).1
  simp only [inlIdentityIdentity_11] at coeffEqConstantCoeff_2
  have s1 := fun j => algBound h0 h1 rk (ne M M0 prodEqMul ((morGt T)ᵀ j)) (fun a => (some ⟨(j, j), le_rfl⟩, a)) (ThetaGaloisAction.valueNeZero _) (coeffEqConstantCoeff_2 j)
  clear co coeffEqConstantCoeff_2 b matrixIdentity_5 hT rk
  generalize rankLeMinpoly T = τ at *
  generalize morGt T = v at *
  have hk : subalgebraInProof M k τ := ⟨hr.1, fkImpl, aevalIdentity_14, fun a b => by rw [matrixIdentity_3, nu]; exact s0.2.2 _ _⟩
  have T' := (d.2 τ hr.1).1
  have xNeZeroIsHomogeneousXNotMem : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  obtain ⟨b1Impl, b2Impl, b3Impl, 𝔩, hl, b4Impl⟩ := mvPolynomialSubring τ k _ hr hk (neIffNumberField h0 f3Impl hk (nu ▸ ne M M0 prodEqMul 0) dX (nu ▸ s0.2.1.trans hX))
  clear mvPolynomialSubring
  have pPImpl : (Module.finrank ℚ k + X * X + 2 : ℝ) ^ e₁ ≤ p := by
    rw [hp]
    push_cast
    gcongr
  obtain ⟨A, D, a1, a2⟩ := detEqFromCols _ _ p T'.mNePolynomial d.1 (Nat.cast_nonneg _) (sizeInProof_2 b3Impl pPImpl)
  clear detEqFromCols
  rw [show ((p : ℝ) + 2) ^ e₂ = δ by exact_mod_cast hδ.symm] at a1
  have hDivNat : ∀ l, D l ≤ δ := fun l => by exact_mod_cast (a1 l).2.1
  obtain ⟨k₁, _, l1, d1, gp⟩ := gp τ k hk
  replace d1 := d1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.cast_le.1 dX) 2))
  have nz : subgroupInProof_19 (MumfordTateBounds.intermediateFieldInProof_9 τ) := fun P => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (ne 2 two_pos dvd_rfl P)
    exact ⟨a, by convert right_ne_zero_of_mul ha using 3; ext i; simp [ThetaFunctions.mulMemOfReal, finrankIdentity]⟩
  replace pt := fun l P k => pt _ _ _ _ (A l) (D l) M P k T' nz (grpOverEqSpan.2 g τ hr.1) (a1 l).1 M0 prodEqMul
  have inlInr_2 : ∀ l, 0 < 2 * D l ^ 2 * M := fun l => by have := (a1 l).1.1; positivity
  obtain ⟨k₂, _, l2Impl, d2, r2⟩ := finiteDimensionalLeFinrank_5 k₁ (b := β) (P := fun (i : Fin (m * r)) K => SubmoduleMatrixCondition K (isAlgClosedIsLocalRing (-J (Fin g) ℤ) (MumfordTateBounds.intermediateFieldInProof_9 τ) M
      ((D i.divNat : ℝ)⁻¹ • toR (derivationInProof (matrixInProof_123 (A i.divNat))) *ᵥ vᵀ i.modNat))) fun i => by
    have G := fun K (le : k₁ ≤ K) σ hσ => gp r v K le (fun j a b => le (l1 ((s1 j).2.2 a b))) σ hσ _ (inlInr_2 i.divNat)
    obtain ⟨K₁, _, u1, y1Impl, w1Impl⟩ := finiteDimensionalLeFinrank_3 k₁ (n := 2 * (2 * D i.divNat ^ 2 * M) ^ 2) (by have := inlInr_2 i.divNat; positivity)
    have : NumberField K₁ := {}
    obtain ⟨K₂, _, primrecGtUnpair, w2Impl, y2⟩ := dg _ _ _ K₁ _ _ T' (inlInr_2 _) fun σ hσ => G K₁ u1 σ hσ (Pi.single i.modNat 1)
    have : NumberField K₂ := {}
    obtain ⟨K₃, _, wittVector, submoduleExpSym, hRLeY⟩ := dg _ _ _ K₂ _ _ T' (inlInr_2 _) fun σ hσ => G K₂ (u1.trans primrecGtUnpair) σ hσ 0
    rw [z1Impl] at y2
    rw [z0] at hRLeY
    refine ⟨K₃, inferInstance, submoduleExpSym.trans ((Nat.mul_le_mul_right _ (w2Impl.trans (Nat.mul_le_mul_right _ w1Impl))).trans ?_),
      fun K le a b => le ((pt _ _ K₃).2 (wittVector (primrecGtUnpair y1Impl)) (fun a b => wittVector (y2 a b)) hRLeY a b)⟩
    have := hDivNat i.divNat
    rw [hβ]
    gcongr
  clear dg
  have : NumberField k₂ := {}
  obtain ⟨𝒜, n2Impl, -, toNNRealSubmodule⟩ := n1 _ _ _ g T' (MumfordTateBounds.hasDerivAtGtEval g τ hr.1) (by simp) s0.1
  clear n1
  have p0 : 0 ≤ sInfAlg (isAlgClosedIsLocalRing (-J (Fin g) ℤ) (MumfordTateBounds.intermediateFieldInProof_9 τ) M 0) := s0.1.elim fun t h =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have hC : c₁ * (sInfAlg (isAlgClosedIsLocalRing (-J (Fin g) ℤ) (MumfordTateBounds.intermediateFieldInProof_9 τ) M 0) + 1) ≤ A₀ * (X + 1) :=
    mul_le_mul ((le_max_right _ _).trans hA) (by linarith [s0.2.1]) (by linarith) (Nat.cast_nonneg _)
  have zzImpl : ∀ y : ℕ, y ≤ Z → ∀ {t : ℝ}, t ≤ y → t ≤ Z := fun y h t ht => ht.trans (Nat.cast_le.2 h)
  have R := pderivGt _ _ _ g k₂ Z (of fun i : Fin (m * r) => (D i.divNat : ℝ)⁻¹ • toR (derivationInProof (matrixInProof_123 (A i.divNat))) *ᵥ vᵀ i.modNat)ᵀ
    T' (MumfordTateBounds.hasDerivAtGtEval g τ hr.1) (by simp) d.1 (Nat.cast_le.2 (d2.trans ((Nat.mul_le_mul_right _ d1).trans (by omega))))
    (fun i j => zzImpl p (by omega) ((abs_neg _).trans_le ((b1Impl i j).trans pPImpl))) s0.1 (zzImpl X (by omega) (s0.2.1.trans hX))
    (fun i => by
      have q1Impl := (toNNRealSubmodule _ ((n2Impl _).2 (s1 i.modNat).1)).1 _ (inlInr_2 i.divNat) (dvd_mul_left _ _)
      have q2Impl := (toNNRealSubmodule _ ((n2Impl _).2 s0.1)).1 _ (inlInr_2 i.divNat) (dvd_mul_left _ _)
      refine ((pt _ _ k).1 q1Impl.1 q2Impl.1).imp_right fun h => zzImpl (2 * (X + A₀ * (X + 1)) +
        (2 * δ) ^ (2 * Fintype.card (idealMvPowerSeries_2 g))) (by omega) (h.trans ?_)
      have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (a1 i.divNat).2.1 zero_le_two)
        (2 * Fintype.card (idealMvPowerSeries_2 g))
      push_cast
      linarith [q1Impl.2, q2Impl.2, s0.2.1, (s1 i.modNat).2.1])
    (fun P x => (subIffLeExp M0 (lo τ hr) P x).imp fun a h => h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (zzImpl (A₀ * (2 + p)) (by omega) (by
        push_cast
        nlinarith [(le_max_left _ _).trans hA, mul_le_mul_of_nonneg_left (b2Impl.trans pPImpl) C0.le, Nat.cast_nonneg (α := ℝ) p])))
      (norm_nonneg _))) (gp _ _ k₂ l2Impl r2)
  obtain ⟨q, v₀, U, q0, y1Impl, y2, hRLeY, maxInProof⟩ := c1 τ hr.1 v (fun l => matrixInProof_123 (A l)) D ((Z + 2) ^ e₄ + δ) hvImpl (fun l => ⟨(a1 l).1.1,
    (hDivNat l).trans (by omega), (a1 l).2.2.1, fun i j => (show |A l (i, 0) (j, 1)| ≤ δ by exact_mod_cast (a1 l).2.2.2 _ _).trans
      (by omega)⟩) a2 (R.mono (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) δ]))
  have valuationLtOne_3 : (p : ℝ) ≤ (X + 2) ^ e := by exact_mod_cast (Nat.le_add_left _ _).trans he
  replace he := (Nat.le_add_right _ _).trans he
  exact ⟨𝔩, q, v₀, U, hl, sizeInProof_2 b4Impl (pPImpl.trans valuationLtOne_3), sizeInProof_2 b3Impl (pPImpl.trans valuationLtOne_3), q0, y1Impl.trans he,
    fun i j => (y2 i j).trans (by exact_mod_cast he), wordInProof hRLeY he, maxInProof⟩

end OptimalSubvarieties.ThetaValueBounds
