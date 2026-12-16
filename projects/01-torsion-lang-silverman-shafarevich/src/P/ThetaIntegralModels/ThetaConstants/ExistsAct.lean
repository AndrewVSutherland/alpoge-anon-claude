module
public import P.ThetaIntegralModels.ThetaConstants.Preimage
public import P.ThetaIntegralModels.ThetaConstants.UnivSummableEq
public import P.ThetaIntegralModels.ThetaConstants.LinearMapDet
public import P.ThetaIntegralModels.ThetaConstants.ProdCexpEqExp

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem castEqOne_2 {R : Type*} [Ring R] {U V : Matrix (Fin g) (Fin g) ℤ} (h : U * V = 1) :
    U.map ((↑) : ℤ → R) * V.map ((↑) : ℤ → R) = 1 := by
  have := congrArg (Int.castRingHom R).mapMatrix h
  rwa [map_mul, map_one] at this

private theorem castIdentity_17 (U : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).map Complex.im =
      (U.map ((↑) : ℤ → ℝ))ᵀ * τ.map Complex.im * U.map ((↑) : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

private theorem siegel_8 {U V : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    SiegelImpl ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) := by
  refine ⟨?_, ?_⟩
  · have h := hτ.1
    unfold Matrix.IsSymm at h ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h, Matrix.mul_assoc]
  · rw [castIdentity_17]
    have hinj : Function.Injective (U.map ((↑) : ℤ → ℝ)).mulVec := by
      intro x y hxy
      have h1 := congrArg (V.map ((↑) : ℤ → ℝ)).mulVec hxy
      simp only [Matrix.mulVec_mulVec, castEqOne_2 hVU, Matrix.one_mulVec] at h1
      exact h1
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hτ.2.conjTranspose_mul_mul_same hinj

private def toFunMapAdd_30 (U : Matrix (Fin g) (Fin g) ℤ) :
    (arithmeticAbelianHeights_4 g → ℂ) →ₗ[ℂ] arithmeticAbelianHeights_4 g → ℂ where
  toFun := elimFactor (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1
  map_add' x y := by
    funext o
    cases o with
    | none => simp [elimFactor]
    | some p =>
      simp only [elimFactor, Option.elim_some, Pi.add_apply, matrixInProof_68, matrixInProof_117, arithmeticAbelianHeights_19, add_smul,
        Finset.sum_add_distrib, Matrix.mul_add, Matrix.add_mul]
      split_ifs <;> simp [add_div]
  map_smul' c x := by
    funext o
    cases o with
    | none => simp [elimFactor]
    | some p =>
      simp only [elimFactor, Option.elim_some, Pi.smul_apply, matrixInProof_68, matrixInProof_117, arithmeticAbelianHeights_19,
        RingHom.id_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_apply]
      split_ifs <;> ring

private theorem linearMapIdentity_59 (U : Matrix (Fin g) (Fin g) ℤ) (x : arithmeticAbelianHeights_4 g → ℂ) :
    fderiv ℂ (elimFactor (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1) x =
      LinearMap.toContinuousLinearMap (toFunMapAdd_30 U) :=
  (LinearMap.toContinuousLinearMap (toFunMapAdd_30 U)).fderiv

private def zModValLt_2 (M : ℕ) [NeZero M] (x : ℤ) : Fin M := ⟨(x : ZMod M).val, ZMod.val_lt _⟩

private theorem zMOD_7 (M : ℕ) [NeZero M] (x : ℤ) : ((zModValLt_2 M x : ℕ) : ℤ) ≡ x [ZMOD M] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simp [zModValLt_2]

private theorem xIdentity_149 {M : ℕ} [NeZero M] {x : Fin M} {y : ℤ} (h : ((x : ℕ) : ℤ) ≡ y [ZMOD M]) :
    x = zModValLt_2 M y := by
  rw [← ZMod.intCast_eq_intCast_iff] at h
  refine Fin.ext ?_
  simp only [zModValLt_2, ← h]
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.2]

private def arithmeticAbelianHeights_253 (M : ℕ) [NeZero M] (A : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M) : Fin g → Fin M :=
  fun i => zModValLt_2 M ((A *ᵥ fun k => ((a k : ℕ) : ℤ)) i)

private theorem zMODGt (M : ℕ) [NeZero M] (A : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M)
    (i : Fin g) : ((arithmeticAbelianHeights_253 M A a i : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((a k : ℕ) : ℤ)) i [ZMOD M] :=
  zMOD_7 M _

private theorem aIdentity_199 (M : ℕ) [NeZero M] {A B : Matrix (Fin g) (Fin g) ℤ} (h : A * B = 1)
    (a : Fin g → Fin M) : arithmeticAbelianHeights_253 M A (arithmeticAbelianHeights_253 M B a) = a := by
  funext i
  symm
  refine xIdentity_149 ?_
  have hs : (A *ᵥ fun k => ((arithmeticAbelianHeights_253 M B a k : ℕ) : ℤ)) i ≡ (A *ᵥ B *ᵥ fun k => ((a k : ℕ) : ℤ)) i [ZMOD M] :=
    Int.ModEq.sum (s := Finset.univ) (f := fun k => A i k * ((arithmeticAbelianHeights_253 M B a k : ℕ) : ℤ))
      (g := fun k => A i k * (B *ᵥ fun k => ((a k : ℕ) : ℤ)) k) fun k _ => (zMODGt M B a k).mul_left _
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at hs
  exact hs.symm

private def equivPerm_44 (M : ℕ) [NeZero M] {A B : Matrix (Fin g) (Fin g) ℤ} (hAB : A * B = 1)
    (hBA : B * A = 1) : Equiv.Perm (Fin g → Fin M) where
  toFun := arithmeticAbelianHeights_253 M A
  invFun := arithmeticAbelianHeights_253 M B
  left_inv a := aIdentity_199 M hBA a
  right_inv a := aIdentity_199 M hAB a

private theorem mulIdentity_1537 {M : ℕ} [NeZero M] (h4 : 4 ∣ M) (A : Matrix (Fin g) (Fin g) ℤ)
    (a : Fin g → Fin M) (s : Fin g → Fin 2) (h : ∀ k, (a k : ℕ) % (M / 2) = (s k : ℕ) * (M / 4)) (j : Fin g) :
    (arithmeticAbelianHeights_253 M A a j : ℕ) % (M / 2) = (arithmeticAbelianHeights_253 2 A s j : ℕ) * (M / 4) := by
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by
    have := NeZero.ne (4 * m)
    omega
  have e2 : 4 * m / 2 = 2 * m := by omega
  have e4 : 4 * m / 4 = m := by omega
  rw [e2, e4] at h ⊢
  have hsmImpl : ∀ k, (s k : ℕ) * m < 2 * m := fun k => by
    have := (s k).2
    nlinarith
  have ha : ∀ k, ((a k : ℕ) : ℤ) ≡ (((s k : ℕ) * m : ℕ) : ℤ) [ZMOD ((2 * m : ℕ) : ℤ)] := fun k =>
    Int.natCast_modEq_iff.2 (by
      unfold Nat.ModEq
      rw [h k, Nat.mod_eq_of_lt (hsmImpl k)])
  have hx : ((arithmeticAbelianHeights_253 (4 * m) A a j : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j [ZMOD ((2 * m : ℕ) : ℤ)] :=
    (zMODGt (4 * m) A a j).of_dvd (Int.natCast_dvd_natCast.2 ⟨2, by ring⟩)
  have hsum : (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j ≡ (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have h1 := Int.ModEq.sum (s := Finset.univ) (f := fun k => A j k * ((a k : ℕ) : ℤ))
      (g := fun k => A j k * (((s k : ℕ) * m : ℕ) : ℤ)) fun k _ => (ha k).mul_left _
    have h2 : ∑ k, A j k * (((s k : ℕ) * m : ℕ) : ℤ) = (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [← h2]
    exact h1
  have hy : (m : ℤ) * ((arithmeticAbelianHeights_253 2 A s j : ℕ) : ℤ) ≡ (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have := (zMODGt 2 A s j).mul_left' (c := (m : ℤ))
    have e : ((2 * m : ℕ) : ℤ) = (m : ℤ) * ((2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e]
    exact this
  have hfin : ((arithmeticAbelianHeights_253 (4 * m) A a j : ℕ) : ℤ) ≡ (((arithmeticAbelianHeights_253 2 A s j : ℕ) * m : ℕ) : ℤ)
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have := (hx.trans hsum).trans hy.symm
    push_cast at this ⊢
    rw [mul_comm ((arithmeticAbelianHeights_253 2 A s j : ℕ) : ℤ) (m : ℤ)]
    exact this
  have hlt : (arithmeticAbelianHeights_253 2 A s j : ℕ) * m < 2 * m := by
    have := (arithmeticAbelianHeights_253 2 A s j).2
    nlinarith
  have := Int.natCast_modEq_iff.1 hfin
  unfold Nat.ModEq at this
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem keyZMODEq {M : ℕ} [NeZero M] (h2 : 2 ∣ M) (A : Matrix (Fin g) (Fin g) ℤ)
    (a b : Fin g → Fin M) (h : ∀ k, (a k : ℕ) % 2 = (b k : ℕ) % 2) (j : Fin g) :
    (arithmeticAbelianHeights_253 M A a j : ℕ) % 2 = (arithmeticAbelianHeights_253 M A b j : ℕ) % 2 := by
  have key : ∀ c : Fin g → Fin M,
      ((arithmeticAbelianHeights_253 M A c j : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((c k : ℕ) : ℤ)) j [ZMOD ((2 : ℕ) : ℤ)] := fun c =>
    (zMODGt M A c j).of_dvd (Int.natCast_dvd_natCast.2 h2)
  have hab : (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j ≡ (A *ᵥ fun k => ((b k : ℕ) : ℤ)) j [ZMOD ((2 : ℕ) : ℤ)] :=
    Int.ModEq.sum (s := Finset.univ) (f := fun k => A j k * ((a k : ℕ) : ℤ))
      (g := fun k => A j k * ((b k : ℕ) : ℤ)) fun k _ => (Int.natCast_modEq_iff.2 (h k)).mul_left _
  exact Int.natCast_modEq_iff.1 (((key a).trans hab).trans (key b).symm)

private theorem powIdentity_1059 {M : ℕ} (hM : 0 < M) : expInProof_7 M ^ (4 * M ^ 2) = -1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [expInProof_7, ← Complex.exp_nat_mul]
  have e : ((4 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = Real.pi * I := by
    push_cast
    field_simp
    ring
  rw [e, Complex.exp_pi_mul_I]

private theorem powEqExp_10 {M : ℕ} (hM : 0 < M) (k : ℕ) :
    expInProof_7 M ^ (8 * M * k) = exp (2 * Real.pi * I / M) ^ k := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [pow_mul, expInProof_7, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  field_simp

private theorem matrixMulVecGt_5 (A : Matrix (Fin g) (Fin g) ℤ) (M : ℕ) (a : Fin g → Fin M) :
    A.map ((↑) : ℤ → ℝ) *ᵥ (fun j => ((a j : ℕ) : ℝ) / M) =
      fun j => ((A *ᵥ fun k => ((a k : ℕ) : ℤ)) j : ℝ) / M := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

private theorem addGt_176 (U : Matrix (Fin g) (Fin g) ℤ) (M : ℕ)
    (b : Fin g → Fin M) :
    (U.map ((↑) : ℤ → ℂ))ᵀ *ᵥ (fun j => (0 : Fin g → ℂ) j + ((b j : ℕ) : ℂ) / M) =
      fun j => (0 : Fin g → ℂ) j + ((Uᵀ *ᵥ fun k => ((b k : ℕ) : ℤ)) j : ℂ) / M := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

theorem existsAct {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {U : Matrix (Fin g) (Fin g) ℤ}
    (hU : IsUnit U.det) : ∃ Γ : ContDiffOnContDiffOnOpensPermData g M, ∀ τ, Γ.act τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ)) := by
  classical
  have : NeZero M := ⟨hM.ne'⟩
  have hUV : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have hMulEqMatrix_13 : Uᵀ * (U⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hVU, Matrix.transpose_one]
  have hMulEqMatrix_17 : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
  have hsym : ∀ τ : Matrix (Fin g) (Fin g) ℂ, τ.IsSymm →
      ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).IsSymm := fun τ hτ => by
    unfold Matrix.IsSymm at hτ ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hτ, Matrix.mul_assoc]
  have hback : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      ((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) *
        (U⁻¹).map ((↑) : ℤ → ℂ) = τ := fun τ => by
    have h1 := castEqOne_2 (R := ℂ) hUV
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  have hMatrixIsSymm : ∀ τ : Matrix (Fin g) (Fin g) ℂ, τ.IsSymm →
      (((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)).IsSymm := fun τ hτ => by
    unfold Matrix.IsSymm at hτ ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hτ, Matrix.mul_assoc]
  have hMatrix_5 : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      (U.map ((↑) : ℤ → ℂ))ᵀ * (((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)) *
        U.map ((↑) : ℤ → ℂ) = τ := fun τ => by
    have h1 := castEqOne_2 (R := ℂ) hVU
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  have matInProof_7 : ∀ c : CharZeroDerivationRankGermData g M, ∃ k : ℕ, ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ),
      prodCexp_2 s τ (fun j => ((U⁻¹ *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j : ℝ) / M)
          (fun j => z j + ((Uᵀ *ᵥ fun k => ((c.2 k : ℕ) : ℤ)) j : ℂ) / M) =
        exp (2 * Real.pi * I / M) ^ k * prodCexp s M τ z (arithmeticAbelianHeights_253 M U⁻¹ c.1, arithmeticAbelianHeights_253 M Uᵀ c.2) := by
    intro c
    obtain ⟨d, k, hd, h⟩ := prodCexpEqExp hM (U⁻¹ *ᵥ fun k => ((c.1 k : ℕ) : ℤ))
      (Uᵀ *ᵥ fun k => ((c.2 k : ℕ) : ℤ))
    have hdc : d = (arithmeticAbelianHeights_253 M U⁻¹ c.1, arithmeticAbelianHeights_253 M Uᵀ c.2) :=
      Prod.ext (funext fun j => xIdentity_149 (hd j).1) (funext fun j => xIdentity_149 (hd j).2)
    subst hdc
    exact ⟨k, h⟩
  choose kf hkf using matInProof_7
  have hZModEqBy_6 : (U.map ((↑) : ℤ → ℂ)).det = expInProof_7 M ^ (if U.det = 1 then 0 else 4 * M ^ 2) := by
    have e : (U.map ((↑) : ℤ → ℂ)).det = (U.det : ℂ) := (RingHom.map_det (Int.castRingHom ℂ) U).symm
    rw [e]
    rcases Int.isUnit_iff.1 hU with h | h
    · simp [h]
    · simp [h, powIdentity_1059 hM]
  have hvol : ∀ d : ℂ, d = 1 ∨ d = -1 → d = expInProof_7 M ^ (if d = 1 then 0 else 4 * M ^ 2) := by
    intro d hd
    rcases hd with h | h
    · simp [h]
    · have hNeInProof : (-1 : ℂ) ≠ 1 := by norm_num
      simp [h, hNeInProof, powIdentity_1059          hM]
  have hdet0 := linearMapDet_2 hU 0
  rw [linearMapIdentity_59] at hdet0
  refine ⟨{
    map := elimFactor (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1
    contDiffOn := (contDiffInProof_7 U).contDiffOn
    mapsTo := fun x hx => by
      change SiegelImpl (matrixInProof_68 _)
      rw [matrixEqAct hsym]
      exact siegel_8 hVU hx
    surjOn := fun y hy => by
      change SiegelImpl (matrixInProof_68 y) at hy
      refine ⟨elimFactor (fun τ => ((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)) (fun _ => 1) y, ?_, ?_⟩
      · change SiegelImpl (matrixInProof_68 _)
        rw [matrixEqAct hMatrixIsSymm]
        exact siegel_8 hUV hy
      · have hy' : arithmeticAbelianHeights_19 (matrixInProof_68 y) = fun p => y (some p) :=
          injectiveMatrix_12 (matrixIdentity_205 (matrixIsSymm_4 _))
        funext o
        cases o with
        | none => simp [elimFactor]
        | some p =>
          change arithmeticAbelianHeights_19 ((U.map ((↑) : ℤ → ℂ))ᵀ * matrixInProof_68 (elimFactor _ _ y) * U.map ((↑) : ℤ → ℂ)) p =
            y (some p)
          rw [matrixEqAct hMatrixIsSymm, hMatrix_5, hy']
    act := fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)
    factor := fun _ => 1
    hMatrixEqAct := fun x => matrixEqAct hsym _ x.1
    map_none := fun x => elimFactorEqFactor _ _ x.1
    cNeZero := fun _ _ => one_ne_zero
    perm := Equiv.prodCongr (equivPerm_44 M hVU hUV) (equivPerm_44 M hMulEqMatrix_13 hMulEqMatrix_17)
    equivPerm_10 := Equiv.prodCongr (equivPerm_44 2 hVU hUV) (equivPerm_44 2 hMulEqMatrix_13 hMulEqMatrix_17)
    exponent := fun c => 8 * M * kf c
    naturalInProof_9 := if LinearMap.det ((LinearMap.toContinuousLinearMap (toFunMapAdd_30 U) :
        (arithmeticAbelianHeights_4 g → ℂ) →L[ℂ] arithmeticAbelianHeights_4 g → ℂ) : (arithmeticAbelianHeights_4 g → ℂ) →ₗ[ℂ] arithmeticAbelianHeights_4 g → ℂ) = 1 then 0
      else 4 * M ^ 2
    naturalInProof_10 := if U.det = 1 then 0 else 4 * M ^ 2
    permEquivPerm := fun a s h j =>
      ⟨mulIdentity_1537 h4 U⁻¹ a.1 s.1 (fun k => (h k).1) j, mulIdentity_1537 h4 Uᵀ a.2 s.2 (fun k => (h k).2) j⟩
    permInProof_2 := fun a b h j =>
      ⟨keyZMODEq (dvd_trans ⟨2, rfl⟩ h4) U⁻¹ a.1 b.1 (fun k => (h k).1) j,
        keyZMODEq (dvd_trans ⟨2, rfl⟩ h4) Uᵀ a.2 b.2 (fun k => (h k).2) j⟩
    expEqIntermediateField := fun τ hτ c => by
      have hτ' := siegel_8 hVU hτ
      have h0 := convRhsTsumEqEq hVU hUV hτ' (fun j => ((c.1 j : ℕ) : ℝ) / M)
        (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
      rw [hback] at h0
      rw [expInProof, expInProof, tsumCongrMultisetEq, tsumCongrMultisetEq, prodCexp, h0,
        matrixMulVecGt_5, addGt_176, hkf, powEqExp_10 hM,
        mul_one]
      rfl
    matrixDetEqDet := fun τ hτ E => by
      have hτ' := siegel_8 hVU hτ
      have mulLeAdd : ∀ i j, prodCexp {j} M τ 0 (E i) = expInProof_7 M ^ (8 * M * kf (E i)) *
          ∑ k, prodCexp {k} M ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) 0
            (arithmeticAbelianHeights_253 M U⁻¹ (E i).1, arithmeticAbelianHeights_253 M Uᵀ (E i).2) * (U.map ((↑) : ℤ → ℂ))ᵀ k j := by
        intro i j
        have h1 := univSummableEq hVU hUV hτ' (fun j => (((E i).1 j : ℕ) : ℝ) / M)
          (fun j => (0 : Fin g → ℂ) j + (((E i).2 j : ℕ) : ℂ) / M) j
        rw [hback] at h1
        rw [prodCexp, h1, matrixMulVecGt_5, addGt_176,
          powEqExp_10 hM, Finset.mul_sum]
        simp only [hkf]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.transpose_apply, Matrix.map_apply]
        ring
      have hmat : (Matrix.of fun i j => prodCexp {j} M τ 0 (E i)) = Matrix.of fun i j =>
          expInProof_7 M ^ (8 * M * kf (E i)) *
            ((Matrix.of fun i k => prodCexp {k} M ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) 0
              (arithmeticAbelianHeights_253 M U⁻¹ (E i).1, arithmeticAbelianHeights_253 M Uᵀ (E i).2)) * (U.map ((↑) : ℤ → ℂ))ᵀ) i j := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, mulLeAdd, Matrix.mul_apply]
        rfl
      rw [matrixDet_5, matrixDet_5, hmat, Matrix.det_mul_column, Matrix.det_mul,
        Matrix.det_transpose, hZModEqBy_6, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, one_pow, mul_one, pow_add]
      ring_nf
      rfl
    opensLinearMap := fun x => by
      rw [linearMapIdentity_59, one_pow, mul_one]
      exact hvol _ hdet0 }, fun τ => rfl⟩

end Arithmetic.AbelianHeights
