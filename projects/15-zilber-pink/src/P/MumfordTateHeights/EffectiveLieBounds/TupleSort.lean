import P.MumfordTateHeights.EffectiveLieBounds.SubringSubalgebra
import P.MumfordTateHeights.EffectiveLieBounds.SmoothHypersurfaces
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties
open OptimalSubvarieties.ThetaValueBounds (valuationLePow Ext)
open OptimalSubvarieties.PolynomialBounds (IBImpl aevalIdentity_14 matrixInProof_208 cardFactorial ofRealEqOne MvPolynomialTotalDegreeCondition_2 SmoothHypersurfacesImpl)
variable {g r : ℕ}

section smImpl
variable {k m n : Type} {X Y : ℕ} {α β : Matrix m n ℚ}
theorem sMODIffPow : subringInProof_5 X α ↔ ∃ D : ℕ, 0 < D ∧ D ≤ X ∧ IBImpl X ((D : ℚ) • α) :=
  ⟨fun ⟨D, A, a, b, c, d⟩ => ⟨D, a, b, A, c, d⟩, fun ⟨D, a, b, A, c, d⟩ => ⟨D, A, a, b, c, d⟩⟩
theorem subringInProof_5.mono (h : subringInProof_5 X α) (hX : X ≤ Y) : subringInProof_5 Y α :=
  let ⟨D, a, b, c⟩ := sMODIffPow.1 h; sMODIffPow.2 ⟨D, a, b.trans hX, c.mono hX⟩
theorem subringInProof_5.aIdentity (h : subringInProof_5 X α) : 0 < X := let ⟨_, a, b, _⟩ := sMODIffPow.1 h; a.trans_le b
theorem subringInProof_289 (h : IBImpl X α) (hX : 0 < X) : subringInProof_5 X α := sMODIffPow.2 ⟨1, one_pos, hX, by simpa using h⟩
def F (c X : ℕ) : ℕ := (c + 2) * (X * X)
theorem polyGt (c : ℕ) {f : ℕ → ℕ} (h : PolynomialBounds.Poly f) : PolynomialBounds.Poly fun N => F c (f N) := (PolynomialBounds.Poly.const _).mul (h.mul h)
theorem succHG (c X : ℕ) : X ≤ F c X := (Nat.le_mul_self X).trans (Nat.le_mul_of_pos_left _ (by omega))
theorem subringInProof_5.up (c : ℕ) (h : subringInProof_5 X α) : subringInProof_5 (F c X) α := h.mono (succHG c X)
theorem subringInProof_5.mul [Fintype m] {c : ℕ} (hc : Fintype.card m ≤ c + 2) {α : Matrix k m ℚ} (h : subringInProof_5 X α) (h' : subringInProof_5 X β) :
    subringInProof_5 (F c X) (α * β) := by
  obtain ⟨D, a, b, e⟩ := sMODIffPow.1 h
  obtain ⟨D', a', b', e'⟩ := sMODIffPow.1 h'
  refine sMODIffPow.2 ⟨D * D', Nat.mul_pos a a', (Nat.mul_le_mul b b').trans (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩
  have := (e.mul e').mono (Nat.mul_le_mul_right _ hc)
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Nat.cast_mul] at this
theorem subringInProof_5.existsCharZeroIsAlgClosed (h : subringInProof_5 X α) : subringInProof_5 X (-α) := let ⟨D, a, b, c⟩ := sMODIffPow.1 h; sMODIffPow.2 ⟨D, a, b, smul_neg (D : ℚ) α ▸ c.existsCharZeroIsAlgClosed⟩
theorem subringInProof_5.algebraicIndependentEqZero (h : subringInProof_5 X α) : subringInProof_5 X αᵀ := let ⟨D, a, b, c⟩ := sMODIffPow.1 h; sMODIffPow.2 ⟨D, a, b, c.algebraicIndependentEqZero⟩
theorem subringInProof_5.add (c : ℕ) (h : subringInProof_5 X α) (h' : subringInProof_5 X β) : subringInProof_5 (F c X) (α + β) := by
  obtain ⟨D, a, b, e⟩ := sMODIffPow.1 h
  obtain ⟨D', a', b', e'⟩ := sMODIffPow.1 h'
  refine sMODIffPow.2 ⟨D * D', Nat.mul_pos a a', (Nat.mul_le_mul b b').trans (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩
  have := ((e.smul D').add (e'.smul D)).mono (Y := F c X) ((Nat.add_le_add (Nat.mul_le_mul_right _ b')
    (Nat.mul_le_mul_right _ b)).trans (by rw [← two_mul]; exact Nat.mul_le_mul_right _ (by omega)))
  rwa [smul_smul, smul_smul, mul_comm (D' : ℚ), ← smul_add, ← Nat.cast_mul] at this
theorem subringInProof_5.intermediateFieldGt (c : ℕ) (h : subringInProof_5 X α) (h' : subringInProof_5 X β) : subringInProof_5 (F c X) (α - β) := sub_eq_add_neg α β ▸ h.add c h'.existsCharZeroIsAlgClosed
end smImpl

theorem matrixSub_15 {g₀ : ℕ} (f : Fin g₀ → Fin g) : IBImpl 1 (evalEqZero_2 ℚ f) := PolynomialBounds.matrixInProof_270.sub' _ _
def prodEqMul (a b c d : ℚ) : matrixSymplecticGroup 1 ℚ := fromBlocks (of fun _ _ => a) (of fun _ _ => b) (of fun _ _ => c) (of fun _ _ => d)
theorem subsingletonElimEq_3 : J (Fin 1) ℚ = prodEqMul 0 (-1) 1 0 := by ext (x | x) (y | y) <;> simp [prodEqMul, J, Subsingleton.elim x y]
theorem subsingletonElimEq_4 : (1 : matrixSymplecticGroup 1 ℚ) = prodEqMul 1 0 0 1 := by
  ext (x | x) (y | y) <;> obtain rfl := Subsingleton.elim x y <;> simp [prodEqMul]
theorem mulEqAdd_149 (a b c d a' b' c' d' : ℚ) : prodEqMul a b c d * prodEqMul a' b' c' d' =
    prodEqMul (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext (x | x) (y | y) <;> simp [prodEqMul, Matrix.mul_apply]
theorem theoEq (a b c d : ℚ) : (prodEqMul a b c d)ᵀ = prodEqMul a c b d := by ext (x | x) (y | y) <;> rfl
theorem mulIdentity_1243 (t a b c d : ℚ) : t • prodEqMul a b c d = prodEqMul (t * a) (t * b) (t * c) (t * d) := by ext (x | x) (y | y) <;> rfl
theorem subIdentity_188 (a b c d a' b' c' d' : ℚ) : prodEqMul a b c d - prodEqMul a' b' c' d' = prodEqMul (a - a') (b - b') (c - c') (d - d') := by
  ext (x | x) (y | y) <;> rfl
theorem subringInProof_454 {X D : ℕ} (h : 0 < D) (h' : D ≤ X) {a b c d : ℚ}
    (H : ∀ x ∈ [a, b, c, d], ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = D * x) : subringInProof_5 X (prodEqMul a b c d) :=
  sMODIffPow.2 ⟨D, h, h', PolynomialBounds.iffMatrixMono.2 (by rintro (i | i) (j | j) <;> exact H _ (by simp [prodEqMul]))⟩

theorem rangeMembership_12 {η : matrixSymplecticGroup g ℚ} (h1 : η * η = η) (h2 : ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η) (i : Fin g)
    (ha : η (.inl i) (.inl i) ≠ 0) {X : ℕ} (hX : subringInProof_5 X η) : ∃ β β' : matrixSymplecticGroup g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
      β' * β = 1 ∧ subringInProof_5 ((F (g + g))^[6] X) β ∧ subringInProof_5 ((F (g + g))^[6] X) β' ∧
      β * η * β' * evalEqZero_2 ℚ (fun _ : Fin 1 => i) = evalEqZero_2 ℚ (fun _ : Fin 1 => i) ∧
      ∀ (j : Fin g) (t : ℚ), j ≠ i → η * evalEqZero_2 ℚ (fun _ : Fin 1 => j) = t • evalEqZero_2 ℚ (fun _ : Fin 1 => j) →
        β' * evalEqZero_2 ℚ (fun _ : Fin 1 => j) = evalEqZero_2 ℚ fun _ : Fin 1 => j := by
  have i1Impl := mulEqOne_31 (R := ℚ) (f := fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)
  have i2Impl := mulIdentity_137 (R := ℚ) (fun _ : Fin 1 => i)
  have i3Impl := mulIdentity_197 (R := ℚ) (fun _ : Fin 1 => i)
  have i4Impl := fun (j : Fin g) (h : j ≠ i) => mulEqZero_5 (R := ℚ) (f := fun _ : Fin 1 => i) (h := fun _ : Fin 1 => j)
    fun _ _ => h.symm
  have powBoundInProof_12 : (evalEqZero_2 ℚ fun _ : Fin 1 => i)ᵀ * (η * evalEqZero_2 ℚ fun _ : Fin 1 => i) = η (.inl i) (.inl i) • 1 := by
    rw [mulEqSubmatrix_3, mulEqSubmatrix]
    have a1 := congrFun₂ h2 (.inl i) (.inl i)
    have a2 := congrFun₂ h2 (.inr i) (.inr i)
    have a3 := congrFun₂ h2 (.inl i) (.inr i)
    simp [Matrix.mul_apply, J, Matrix.one_apply] at a1 a2 a3
    ext (x | x) (y | y) <;> simp [Subsingleton.elim x y] <;> linarith
  have s0 := subringInProof_289 ((matrixSub_15 fun _ : Fin 1 => i).mono hX.aIdentity) hX.aIdentity
  have s1 := subringInProof_289 ((PolynomialBounds.matrixInProof_270 (n := idealMvPowerSeries_2 g)).mono hX.aIdentity) hX.aIdentity
  obtain ⟨D, d1, d2, d3⟩ := sMODIffPow.1 hX
  obtain ⟨z, z1Impl, z2Impl⟩ := PolynomialBounds.iffMatrixMono.1 d3 (.inl i) (.inl i)
  rw [Matrix.smul_apply, smul_eq_mul] at z2Impl
  generalize η (.inl i) (.inl i) = a at ha powBoundInProof_12 z2Impl
  generalize (evalEqZero_2 ℚ fun _ : Fin 1 => i) = ι at *
  have z0 : z ≠ 0 := fun e => mul_ne_zero (Nat.cast_ne_zero.2 d1.ne') ha (by rw [← z2Impl, e, Int.cast_zero])
  have powMemAddSubmonoid : ((z.sign * D : ℤ) : ℚ) = z.natAbs * a⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ ha, Int.cast_mul, Int.cast_natCast, mul_assoc, ← z2Impl, Nat.cast_natAbs]
    exact_mod_cast Int.sign_mul_self_eq_abs z
  have finCasesExacts : |z.sign * D| ≤ X := by rw [abs_mul, Int.abs_sign_of_ne_zero z0]; simpa using d2
  have hm : ∀ x ∈ [0, 1, -1, a⁻¹, -a⁻¹], ∃ y : ℤ, |y| ≤ X ∧ (y : ℚ) = z.natAbs * x := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨0, by simp, by simp⟩, ⟨|z|, by simpa using z1Impl, by simp⟩, ⟨-|z|, by simpa using z1Impl, by simp⟩, ⟨_, finCasesExacts, powMemAddSubmonoid⟩,
      ⟨-_, (abs_neg _).trans_le finCasesExacts, by rw [Int.cast_neg, powMemAddSubmonoid, mul_neg]⟩, by simp⟩
  have hn : ∀ x ∈ [0, 1, -1, a, -a], ∃ y : ℤ, |y| ≤ X ∧ (y : ℚ) = D * x := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨0, by simp, by simp⟩, ⟨D, by simpa using d2, by simp⟩, ⟨-D, by simpa using d2, by simp⟩, ⟨_, z1Impl, z2Impl⟩,
      ⟨-_, (abs_neg _).trans_le z1Impl, by rw [Int.cast_neg, z2Impl, mul_neg]⟩, by simp⟩
  have connInProof : z.natAbs ≤ X := by rw [Int.abs_eq_natAbs] at z1Impl; exact_mod_cast z1Impl
  obtain ⟨m, m', n, n', smImpl, subgroupZMod_6, isUnitEqMul, hSubgroupZModSubring, e1, e2, e3Impl, e4, e5, e6⟩ : ∃ m m' n n' : matrixSymplecticGroup 1 ℚ, subringInProof_5 X m ∧ subringInProof_5 X m' ∧ subringInProof_5 X n ∧ subringInProof_5 X n' ∧
      mᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * m' ∧ m'ᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * m ∧ a • m = n ∧ a • m' = n' ∧ m' * n = 1 ∧
      (1 - n') * (1 - n) = 1 := by
    refine ⟨prodEqMul 0 (-a⁻¹) 1 1, prodEqMul 1 a⁻¹ (-1) 0, prodEqMul 0 (-1) a a, prodEqMul a 1 (-a) 0,
      subringInProof_454 (Int.natAbs_pos.2 z0) connInProof fun x hx => hm x (by grind), subringInProof_454 (Int.natAbs_pos.2 z0) connInProof fun x hx => hm x (by grind),
      subringInProof_454 d1 d2 fun x hx => hn x (by grind), subringInProof_454 d1 d2 fun x hx => hn x (by grind), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [subsingletonElimEq_3, subsingletonElimEq_4, mulEqAdd_149, theoEq, mulIdentity_1243, subIdentity_188] <;> congr 1 <;> simp [ha]
  have s2 := subringInProof_289 ((PolynomialBounds.matrixInProof_270 (n := idealMvPowerSeries_2 1)).mono hX.aIdentity) hX.aIdentity
  have c1 : Fintype.card (idealMvPowerSeries_2 g) ≤ g + g + 2 := by simp
  have c2 : Fintype.card (idealMvPowerSeries_2 1) ≤ g + g + 2 := by simp
  have h3 : ∀ M : Matrix (idealMvPowerSeries_2 g) (idealMvPowerSeries_2 1) ℚ, η * (η * M) = η * M := fun M => by rw [← Matrix.mul_assoc, h1]
  obtain ⟨w, hw⟩ : ∃ w, w = η * ι * m - ι := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = m' * (ιᵀ * η) - ιᵀ := ⟨_, rfl⟩
  have equivPerm : subringInProof_5 _ w := hw ▸ ((hX.mul c1 s0).mul c2 (smImpl.up _)).intermediateFieldGt (g + g) ((s0.up _).up _)
  have hTopIdentity_5 : subringInProof_5 _ w' := hw' ▸ ((subgroupZMod_6.up _).mul c2 (s0.algebraicIndependentEqZero.mul c1 hX)).intermediateFieldGt (g + g) ((s0.algebraicIndependentEqZero.up _).up _)
  have constantCoeffEqAdd : ∀ n : matrixSymplecticGroup 1 ℚ, subringInProof_5 X n → subringInProof_5 ((F (g + g))^[6] X) (1 - w * ((1 - n) * w')) := fun n h =>
    (((((s1.up _).up _).up _).up _).up _).intermediateFieldGt _ ((equivPerm.up _).mul c2 ((((s2.intermediateFieldGt _ h).up _).up _).mul c2 hTopIdentity_5))
  have a1 : wᵀ * J (Fin g) ℚ = J (Fin 1) ℚ * w' := by
    rw [hw, hw', transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, h2,
      ← Matrix.mul_assoc ιᵀ, i3Impl, Matrix.mul_assoc, ← Matrix.mul_assoc mᵀ, e1, Matrix.mul_sub, Matrix.mul_assoc]
  have a2 : w'ᵀ * J (Fin 1) ℚ = J (Fin g) ℚ * w := by
    rw [hw, hw', transpose_sub, transpose_mul, transpose_mul, transpose_transpose, Matrix.sub_mul, Matrix.mul_assoc, e2,
      Matrix.mul_assoc, ← Matrix.mul_assoc ι, ← i2Impl, Matrix.mul_assoc, ← Matrix.mul_assoc ηᵀ, h2, Matrix.mul_sub,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have a3 : (1 - n')ᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * (1 - n) := by
    rw [← e3Impl, ← e4, transpose_sub, transpose_smul, sub_mul, smul_mul_assoc, e2, mul_sub, mul_smul_comm]; simp
  have a4Impl : w' * (η * ι * m) = 1 - n := by
    rw [hw', ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc m', Matrix.mul_assoc ιᵀ, h3, powBoundInProof_12, sub_mul, mul_assoc,
      smul_one_mul, e3Impl, e5]
  have ackBound_2 : w' * ι = n' - 1 := by
    rw [hw', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, powBoundInProof_12, i1Impl, mul_smul_comm, mul_one, e4]
  have ackBound_3 : w' * w = (1 - n) + (1 - n') := by rw [hw, Matrix.mul_sub, a4Impl, ackBound_2]; abel
  have e7Impl := mul_eq_one_comm.1 e6
  have oneLeNorm := constantCoeffEqAdd _ hSubgroupZModSubring
  have hTuple := constantCoeffEqAdd _ isUnitEqMul
  generalize 1 - n = c' at *
  generalize 1 - n' = c at *
  have b1Impl : (1 - w * (c' * w')) * (1 - w * (c * w')) = 1 := by
    have : w * (c' * w') * (w * (c * w')) = w * ((c' * ((w' * w) * c)) * w') := by simp only [Matrix.mul_assoc]
    rw [sub_mul, mul_sub, mul_sub, this, ackBound_3, add_mul, e7Impl, mul_add, ← mul_assoc, e7Impl, Matrix.add_mul, Matrix.mul_add]
    simp
  have b2Impl : (1 - w * (c * w')) * (η * ι * m) = ι := by
    rw [Matrix.sub_mul, Matrix.mul_assoc w, Matrix.mul_assoc c, a4Impl, e6, hw]; simp
  refine ⟨1 - w * (c * w'), 1 - w * (c' * w'), ?_, b1Impl, ?_, ?_, ?_, fun j t hj h => ?_⟩
  · rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, Matrix.mul_assoc, a1, Matrix.mul_assoc, ← Matrix.mul_assoc cᵀ, a3,
      Matrix.mul_assoc, ← Matrix.mul_assoc w'ᵀ, a2, mul_sub, Matrix.mul_assoc]
    simp
  · exact oneLeNorm
  · exact hTuple
  · have : (1 - w * (c' * w')) * ι = η * ι * m := by
      conv_lhs => rw [← b2Impl, ← Matrix.mul_assoc, b1Impl, Matrix.one_mul]
    rw [Matrix.mul_assoc, this, Matrix.mul_assoc, Matrix.mul_assoc η ι, h3, ← Matrix.mul_assoc η ι, b2Impl]
  · rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hw', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, h,
      Matrix.mul_smul, i4Impl j hj]
    simp

theorem cardPoly : MvPolynomialSubgroupCondition := fun g => by
  have c1 : Fintype.card (idealMvPowerSeries_2 g) ≤ g + g + 2 := by simp
  have H : ∀ S : Finset (Fin g), ∃ f, PolynomialBounds.Poly f ∧ ∀ (X : ℕ) (ε : matrixSymplecticGroup g ℚ), subringInProof_5 X ε → ε * ε = ε →
      εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → ∃ α ∈ symplecticGroup (Fin g) ℚ, ∃ η, subringInProof_5 (f X) α ∧ subringInProof_5 (f X) η ∧ η * η = η ∧
        ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η ∧ α * ε = η * α ∧ ∀ j ∈ S, ∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          η * evalEqZero_2 ℚ (fun _ : Fin 1 => j) = t • evalEqZero_2 ℚ fun _ : Fin 1 => j := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, PolynomialBounds.Poly.idImpl, fun X ε a b c => ⟨1, one_mem _, ε, subringInProof_289 (PolynomialBounds.matrixInProof_270.mono a.aIdentity) a.aIdentity, a, b, c, by simp,
        by simp⟩⟩
    | insert i S hi ih =>
      obtain ⟨f, hf, ih⟩ := ih
      refine ⟨fun X => (F (g + g))^[9] (f X), by iterate 9 refine polyGt _ ?_
                                                 exact hf, fun X ε a b c => ?_⟩
      obtain ⟨α, h1, η, h2, h3, h4, h5, h6Impl, h7⟩ := ih X ε a b c
      obtain ⟨β, β', k1Impl, k2Impl, k3, k4, ⟨t, mvPolynomialInProof, k5⟩, k6⟩ : ∃ β β' : matrixSymplecticGroup g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
          β' * β = 1 ∧ subringInProof_5 ((F (g + g))^[7] (f X)) β ∧ subringInProof_5 ((F (g + g))^[7] (f X)) β' ∧ (∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          β * η * β' * evalEqZero_2 ℚ (fun _ : Fin 1 => i) = t • evalEqZero_2 ℚ (fun _ : Fin 1 => i)) ∧ ∀ j ∈ S,
            β' * evalEqZero_2 ℚ (fun _ : Fin 1 => j) = evalEqZero_2 ℚ fun _ : Fin 1 => j := by
        by_cases h0 : η (.inl i) (.inl i) = 0
        · obtain ⟨β, β', k1Impl, k2Impl, k3, k4, k5, k6⟩ := rangeMembership_12 (η := 1 - η) (by rw [sub_mul, mul_sub, mul_sub, h4]; simp)
            (by rw [transpose_sub, sub_mul, mul_sub, h5]; simp) i (by simp [h0])
            ((subringInProof_289 (PolynomialBounds.matrixInProof_270.mono h3.aIdentity) h3.aIdentity).intermediateFieldGt (g + g) h3)
          refine ⟨β, β', k1Impl, k2Impl, k3, k4, ⟨0, .inl rfl, ?_⟩, fun j hj => ?_⟩
          · rw [mul_sub, sub_mul, mul_one, mul_eq_one_comm.1 k2Impl, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at k5
            rw [k5, zero_smul]
          · obtain ⟨t, -, ht⟩ := h7 j hj
            exact k6 j (1 - t) (fun e => hi (e ▸ hj)) (by rw [Matrix.sub_mul, ht, sub_smul]; simp)
        · obtain ⟨β, β', k1Impl, k2Impl, k3, k4, k5, k6⟩ := rangeMembership_12 h4 h5 i h0 (h3.up (g + g))
          exact ⟨β, β', k1Impl, k2Impl, k3, k4, ⟨1, .inr rfl, by rw [k5, one_smul]⟩, fun j hj =>
            let ⟨t, _, ht⟩ := h7 j hj; k6 j t (fun e => hi (e ▸ hj)) ht⟩
      have hSubringIdentity_25 : ∀ A : matrixSymplecticGroup g ℚ, subringInProof_5 (f X) A → subringInProof_5 ((F (g + g))^[7] (f X)) A := fun A h =>
        ((((((h.up _).up _).up _).up _).up _).up _).up _
      have frameInProof_6 : β'ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β := by
        have := congrArg transpose k1Impl
        rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_inj] at this
        exact this.symm
      have frameInProof_7 : ∀ M : matrixSymplecticGroup g ℚ, β' * (β * M) = M := fun M => by rw [← mul_assoc, k2Impl, one_mul]
      refine ⟨β * α, mul_mem (SymplecticGroup.mem_iff'.2 (by rw [k1Impl, mul_assoc, k2Impl, mul_one])) h1, β * η * β',
        (k3.mul c1 (hSubringIdentity_25 _ h2)).up _, (k3.mul c1 (hSubringIdentity_25 _ h3)).mul c1 (k4.up _), ?_, ?_, ?_, fun j hj => ?_⟩
      · simp only [mul_assoc, frameInProof_7]; rw [← mul_assoc η η, h4]
      · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, k1Impl, ← mul_assoc ηᵀ, h5, mul_assoc, ← mul_assoc β'ᵀ, frameInProof_6]
        simp only [mul_assoc]
      · simp only [mul_assoc, frameInProof_7, h6Impl]
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨t, mvPolynomialInProof, k5⟩
        · obtain ⟨t, a, ht⟩ := h7 j hj
          refine ⟨t, a, ?_⟩
          rw [Matrix.mul_assoc, k6 j hj, Matrix.mul_assoc, ht, Matrix.mul_smul]
          conv_lhs => rw [← k6 j hj, ← Matrix.mul_assoc, mul_eq_one_comm.1 k2Impl, Matrix.one_mul]
  obtain ⟨f, hf, H⟩ := H Finset.univ
  obtain ⟨c, hc⟩ := polyGt (g + g) hf
  refine ⟨c, fun X ε a b d => ?_⟩
  obtain ⟨α, h1, η, h2, -, -, -, h6Impl, h7⟩ := H X ε a b d
  choose t t1 t2 using fun j => h7 j (Finset.mem_univ j)
  have e : η = diagonal fun x => t (Sum.elim id id x) := by
    ext x (y | y)
    · have := congrFun₂ ((mulEqSubmatrix_3 _ η).symm.trans (t2 y)) x (.inl 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [evalEqZero_2, Matrix.one_apply, h] using this
    · have := congrFun₂ ((mulEqSubmatrix_3 _ η).symm.trans (t2 y)) x (.inr 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [evalEqZero_2, Matrix.one_apply, h] using this
  refine ⟨_, (Finset.card_filter_le Finset.univ fun i => (t ∘ Tuple.sort t) i ≤ 0).trans (by simp),
    (evalEqZero_2 ℚ (Tuple.sort t))ᵀ * α, mul_mem (SymplecticGroup.mem_iff.2 ?_) h1,
    ((subringInProof_289 ((matrixSub_15 _).mono h2.aIdentity) h2.aIdentity).algebraicIndependentEqZero.mul c1 h2).mono (hc X), ?_⟩
  · rw [mulIdentity_197, transpose_transpose, mul_assoc, mulEqOne_31 (Tuple.sort t).injective, mul_one]
  · have := congrArg transpose (diagonalIdentity_5 (fun x => t (Sum.elim id id x)) (Tuple.sort t))
    rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose] at this
    rw [mul_assoc, h6Impl, e, ← mul_assoc, this, mul_assoc]
    congr 2
    have k : ∀ i : Fin g, t (Tuple.sort t i) =
        if (Finset.univ.filter fun i => (t ∘ Tuple.sort t) i ≤ 0).card ≤ (i : ℕ) then 1 else 0 := fun i => by
      have q := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := 0) (Tuple.monotone_sort t)
      split_ifs with h
      · exact (t1 _).resolve_left fun e => h.not_gt (q.2 e.le)
      · exact (t1 _).resolve_right fun e => absurd (e.symm.trans_le (q.1 (not_le.1 h))) (by norm_num)
    funext x
    rcases x with x | x <;> exact k x

end OptimalSubvarieties.EffectiveLieBounds
