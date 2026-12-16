import P.EffectiveAbelianVarieties.RiemannForms.ComputableMatrixConditionCondition
import P.EffectiveAbelianVarieties.RiemannForms.LevelFactorial
import P.EffectiveAbelianVarieties.RiemannForms.MulIdentity
import P.EffectiveAbelianVarieties.ComputableUniformBounds.Dense

namespace ExplicitAbelianVarieties

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {g M k : ℕ}

theorem existsCardCode {X T : Type} [Nonempty X] (S : Finset T) {R : X → X → Prop} {code : X → T → Prop}
    (h : ∀ x y t, code x t → code y t → R x y) :
    ∃ S' : Finset X, S'.card ≤ S.card ∧ ∀ x, ∀ t ∈ S, code x t → ∃ y ∈ S', R x y := by
  classical
  exact ⟨S.image fun t => Classical.epsilon (code · t), Finset.card_image_le, fun x t ht hx =>
    ⟨_, Finset.mem_image_of_mem _ ht, h x _ t hx (Classical.epsilon_spec (p := (code · t)) ⟨x, hx⟩)⟩⟩

open ThetaCharacteristics.K Module Height in
theorem mulIdentity_262 (M₀ : M ≠ 0) (h8Impl : 8 ∣ M) (level : factorialInProof_6 g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ), S.card ≤ sumInProof_5 g M H ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : MatrixRootIntermediateFieldData g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S, ∃ (T : Matrix (Fin g) (Fin g) ℂ)
        (U : Matrix _ _ ℤ), T * matrixInProof_84 z.Ω = matrixInProof_84 Ω * U.map ((↑) : ℤ → ℂ) ∧
          Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  classical
  obtain ⟨Z, c, m⟩ := xMemZ (flatMapComputableGt ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨S, hS, rep⟩ := existsCardCode (Fintype.piFinset fun _ : toLexInProof (Fin g) M × toLexInProof (Fin g) M => Z)
    (R := fun Ω Ω' : Matrix (Fin g) (Fin g) ℂ => subringMvPolynomial Ω' ∧ ∃ c : ℂ, intermediateFieldInProof_3 M Ω = c • intermediateFieldInProof_3 M Ω')
    (code := fun Ω t => subringMvPolynomial Ω ∧ t = fun b => intermediateFieldInProof_3 M Ω b.1 / intermediateFieldInProof_3 M Ω b.2) fun Ω Ω' t ⟨s, e⟩ ⟨s', e'⟩ => by
      obtain ⟨b, hb⟩ := Function.ne_iff.1 (valuationIdentityNeZero s (even_iff_two_dvd.2 (.trans (by decide) h8Impl)) M₀ 0)
      replace hb : intermediateFieldInProof_3 M Ω b ≠ 0 := fun q => hb (by
        rw [valuationIdentityEqIntermediate s, algebraicIndependentEqZero, zero_add, show intermediateFieldInProof _ _ = 0 from q, mul_zero, Pi.zero_apply])
      refine ⟨s', intermediateFieldInProof_3 M Ω b / intermediateFieldInProof_3 M Ω' b, funext fun a => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun (e'.symm.trans e) (a, b),
        div_mul_cancel₀ _ hb]
  refine ⟨S, hS.trans (by simpa [sumInProof_5] using Nat.pow_le_pow_left c _), fun L _ _ z hd hy => ?_⟩
  obtain ⟨Ω, mem, s, c, q⟩ := rep z.Ω _ (Fintype.mem_piFinset.2 fun b => by
    obtain ⟨κ, infinitePlaceInProof, e⟩ := z.addSubgroupInProof_4
    obtain ⟨l, a, o, r⟩ := foldrEqZero z.i hd ((mulHeightBoundInProof z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ infinitePlaceInProof, Function.comp_apply] using r)
    ⟨z.pNeEval, rfl⟩
  exact ⟨Ω, mem, mulIdentity_207 z M₀ level s q⟩

omit [DecidableEq κ] in
theorem BijectiveCondition.matrixMapMul_4 {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ} (h : BijectiveCondition P j) (h' : BijectiveCondition P' j')
    {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ} (k : P' * U.map ((↑) : ℤ → ℂ) = A * P) : ComplexCondition_2 j j' U := by
  have m (X Y : Matrix κ κ ℝ) : (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P' * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) =
      P' * (j' * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h'.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  ext a b
  exact congrFun (h'.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i => congrFun (congrFun e i) b)) a

theorem mulIdentity_266 {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0) (h : D * C = k • 1) : C * D = k • 1 := by
  have d : C.det ≠ 0 := fun e => by
    have := congrArg det h
    rw [det_mul, e, mul_zero, ← natCast_zsmul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 k₀) this.symm
  have e : C * D * C * C.adjugate = k • 1 * C * C.adjugate := by
    rw [Matrix.mul_assoc C, h, Matrix.mul_smul, Matrix.smul_mul k 1, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ C, mul_adjugate, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_one] at e
  exact smul_right_injective _ d e

def zMod_151 (k : ℕ) (C : Matrix κ κ ℤ) : Set (κ → ZMod k) := Set.range fun (m : κ → ℤ) i => (C *ᵥ m) i

theorem cEqMul {C C' D : Matrix κ κ ℤ} (h : C' * D = k • 1)
    (e : zMod_151 k C = zMod_151 k C') : ∃ a, C = C' * a := by
  have (l : κ) : ∃ m, C *ᵥ Pi.single l 1 = C' *ᵥ m := by
    obtain ⟨m, hm⟩ := e.le ⟨Pi.single l 1, rfl⟩
    choose q hq using fun j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hm j)
    refine ⟨m + D *ᵥ q, funext fun j => ?_⟩
    rw [mulVec_add, mulVec_mulVec, h, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, ← hq,
      add_sub_cancel]
  choose m hm using this
  refine ⟨of fun i l => m l i, ext fun i l => ?_⟩
  simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (hm l) i

def MatrixIsUnitCondition_4 (k : ℕ) (x : Matrix (ComplexCarrier g) (ComplexCarrier g) ℝ × Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ)
    (t : Matrix (Fin g) (Fin g) ℂ × Set (ComplexCarrier g → ZMod k)) : Prop :=
  ∃ (N : Matrix (Fin g) (Fin g) ℂ) (C D : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ), IsUnit N.det ∧
    BijectiveCondition (N * (matrixInProof_84 t.1 * C.map ((↑) : ℤ → ℂ))) x.1 ∧ Cᵀ * -J (Fin g) ℤ * C = x.2 ∧ D * C = k • 1 ∧
      zMod_151 k C = t.2

theorem MatrixIsUnitCondition_4.isomorphicImpl (k₀ : k ≠ 0) {x y : Matrix (ComplexCarrier g) (ComplexCarrier g) ℝ × Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ} {t}
    (hx : MatrixIsUnitCondition_4 k x t) (hy : MatrixIsUnitCondition_4 k y t) : ∃ a, IsUnit a ∧ ComplexCondition_2 x.1 y.1 a ∧ aᵀ * y.2 * a = x.2 := by
  obtain ⟨N, C, D, u, p, f, d, r⟩ := hx
  obtain ⟨N', C', D', -, p', f', d', r'⟩ := hy
  obtain ⟨a, ha⟩ := cEqMul (mulIdentity_266 k₀ d') (r.trans r'.symm)
  obtain ⟨b, hb⟩ := cEqMul (mulIdentity_266 k₀ d) (r'.trans r.symm)
  have differentiableOnIdentity : a * b = 1 := by
    have : D' * C' = D' * C' * (a * b) := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc C', ← ha, ← hb]
    rw [d', Matrix.smul_mul, Matrix.one_mul, ← natCast_zsmul, ← natCast_zsmul] at this
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 k₀) this).symm
  refine ⟨a, .of_mul_eq_one b differentiableOnIdentity, p.matrixMapMul_4 p' (A := N' * N⁻¹) ?_, ?_⟩
  · rw [Matrix.mul_assoc N' N⁻¹, nonsing_inv_mul_cancel_left _ _ u, ha, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 2
    exact (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  · rw [← f, ← f', ha, transpose_mul]
    simp only [Matrix.mul_assoc]

theorem zMod_103 {Ω Ω' N T : Matrix (Fin g) (Fin g) ℂ} {C D U E : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ} {j}
    (d : N.det ≠ 0) (p : BijectiveCondition (N * (matrixInProof_84 Ω * C.map ((↑) : ℤ → ℂ))) j) (f : Cᵀ * -J (Fin g) ℤ * C = E)
    (i : D * C = k • 1) (t : T * matrixInProof_84 Ω = matrixInProof_84 Ω' * U.map ((↑) : ℤ → ℂ))
    (u : Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ) : MatrixIsUnitCondition_4 k (j, E) (Ω', zMod_151 k (U * C)) := by
  have m (X Y : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨V, hV⟩ : ∃ V, V * U = 1 := ⟨-J (Fin g) ℤ * (Uᵀ * J (Fin g) ℤ), by
    rw [Matrix.mul_assoc, u, Matrix.neg_mul, J_squared, neg_neg]⟩
  have hT : IsUnit T.det := by
    refine isUnit_det_of_right_inverse (B := matrixInProof_84 Ω * V.map ((↑) : ℤ → ℂ) *
      (fromRows 0 1 : Matrix (ComplexCarrier g) (Fin g) ℂ)) ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t, Matrix.mul_assoc (matrixInProof_84 Ω'), ← m, mul_eq_one_comm.1 hV]
    simp [fromCols_mul_fromRows]
  refine ⟨N * T⁻¹, U * C, D * V, ?_, ?_, ?_, ?_, rfl⟩
  · rw [det_mul]
    exact d.isUnit.mul (isUnit_nonsing_inv_det T hT)
  · rwa [m, ← Matrix.mul_assoc _ (U.map _), ← t, Matrix.mul_assoc N, Matrix.mul_assoc T,
      nonsing_inv_mul_cancel_left _ _ hT]
  · rw [← f, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul, i]

open NumberField Module BotLtDvdMulTheory AlgebraicNumberSetting ThetaConstants ThetaConstants.repEqZero subgroupInProof_3 in
theorem ValuationSubringRegularOnCondition.algebraMapEqZero_2 {K : GaloisIsCommMonObjOfIsProperOfTheory.snocLast} [NumberField K] {A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K} {σ : K →+* ℂ} {U}
    {t : Fin (GaloisIsCommMonObjOfIsProperOfTheory.dim A) → _} {u : _ →+ GaloisIsCommMonObjOfIsProperOfTheory.Pt A σ} {b n : ℕ} {Ω} (h : ValuationSubringRegularOnCondition u.ker Ω k) (k₀ : k ≠ 0)
    (M₀ : M ≠ 0) (h8Impl : 8 ∣ M) (hb : finrank ℚ K ≤ b) (hA : GaloisIsCommMonObjOfIsProperOfTheory.dim A ≤ b)
    (good : ∀ (w : GaloisIsCommMonObjOfIsProperOfTheory.MatrixSubmoduleArithmeticAction K) (E : GaloisIsCommMonObjOfIsProperOfTheory.RankMatrixCondition w), n < E.p → GaloisIsCommMonObjOfIsProperOfTheory.MvPolynomialSubtypeCondition A w)
    (x : GaloisIsCommMonObjOfIsProperOfTheory.OpensSurjSurjectiveData (U := U) t u) : ∃ (L : GaloisIsCommMonObjOfIsProperOfTheory.snocLast) (_ : NumberField L) (z : MatrixRootIntermediateFieldData _ M L),
      z.Ω = Ω ∧ finrank ℚ L ≤ factorialTowerConst (b + M + k) := by
  obtain ⟨mvPowerSeriesPderiv, N, hN, ker, exp⟩ := h
  obtain ⟨P, out, -⟩ := unionEqNumberField K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := inlInrDet (A := comapIffValuation A) (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ mvPowerSeriesPderiv hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := liftNumberField (n := b + M + k) (hb.trans (by omega))
    (by omega) M₀ (by omega) h8Impl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.detNeAlgebraMap k₀ r)
    (by omega) k₀ le_add_self fun _ => B.natDegreeEqQ k₀ r
  exact ⟨L, ‹_›, z, eq, le_add_right deg⟩

theorem computableIdentity_3 {α : Type} [Primcodable α] {b m f h g : α → ℕ} (hb : Computable b) (hm : Computable m)
    (hf : Computable f) (hh : Computable h) (hg : Computable g) : ∃ Y : α → ℕ, Computable Y ∧
      ∀ x, factorialTowerConst (b x + m x + f x) + h x + (g x + g x + 1 + m x) = Y x :=
  have := computableInProof_2
  ⟨fun x => factorialTowerConst (b x + m x + f x) + h x + (g x + g x + 1 + m x), by fun_prop, fun _ => rfl⟩

theorem computableFactorial_7 : Computable factorialInProof_6 := by
  have h : Computable fun g => denseInProof_4 g 2 := computableInProof_3.comp .id (.const 2)
  unfold factorialInProof_6
  exact ComputableAlgebraicNumbers.affineHeightIdeal.mul (.const 2) (ComputableAlgebraicNumbers.affineHeightIdeal.instFactorialMax (ComputableAlgebraicNumbers.affineHeightIdeal.mul (by fun_prop) h))

theorem computableEqSum {α : Type} [Primcodable α] {m f h g : α → ℕ} (hm : Computable m) (hf : Computable f)
    (hh : Computable h) (hg : Computable g) : ∃ R : α → ℕ, Computable R ∧
      ∀ x, R x = sumInProof_5 (g x) (m x) (3 ^ h x) * 2 ^ f x ^ (g x + g x) := by
  refine ⟨_, ?_, fun _ => rfl⟩
  obtain ⟨W, hW, e⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H,
      ((flatMapComputableGt ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum = W H :=
    ⟨_, AlgebraicNumberSetting.affineHeightIdeal.computableGtSum (AlgebraicNumberSetting.affineHeightIdeal.map computableGtPow_2 (AlgebraicNumberSetting.affineHeightIdeal.computableGt_3 .snd)), fun _ => rfl⟩
  simp only [sumInProof_5, e]
  fun_prop

theorem lowLevel {β : ℕ → ℕ} (hβ : Computable β) (l : ComputableFactorialCondition_3 β) : ComputableMatrixCondition_6 β := by
  classical
  obtain ⟨H, hH, low⟩ := l
  obtain ⟨Q, hQ, q⟩ := logHeightBound_5
  obtain ⟨M, hM, M₀, h8Impl, level⟩ : ∃ M : ℕ → ℕ, Computable M ∧ (∀ g, M g ≠ 0) ∧ (∀ g, 8 ∣ M g) ∧
      ∀ g, factorialInProof_6 g ∣ M g :=
    ⟨fun g => 8 * factorialInProof_6 g, ComputableAlgebraicNumbers.affineHeightIdeal.mul (.const 8) computableFactorial_7,
      fun g => by unfold factorialInProof_6; positivity, fun _ => dvd_mul_right _ _, fun _ => dvd_mul_left _ _⟩
  obtain ⟨G, hG, bound⟩ : ∃ G : ℕ × ℕ → ℕ, Computable G ∧ ∀ n k, H n k = G (n, k) := ⟨_, hH, fun _ _ => rfl⟩
  simp only [bound] at low
  obtain ⟨Y, hY, y⟩ := computableIdentity_3 (α := (ℕ × ℕ) × ℕ) (b := fun x => β x.1.1) (m := fun x => M x.2)
    (f := fun x => x.1.2.factorial) (h := fun x => G x.1) (g := fun x => x.2) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) .snd
  obtain ⟨R, hR, r⟩ := computableEqSum (α := (ℕ × ℕ) × ℕ) (m := fun x => M x.2) (f := fun x => x.1.2.factorial)
    (h := fun x => Q (Y x) + Y x) (g := fun x => x.2) (by fun_prop) (by fun_prop) (by fun_prop) .snd
  obtain ⟨B, hB, sum⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ x, ∀ g ≤ β x.1, R (x, g) ≤ B x :=
    ⟨fun x => ((List.range (β x.1 + 1)).map fun g => R (x, g)).sum, by fun_prop,
      fun x g => rangeBound_3 fun g => R (x, g)⟩
  refine ⟨fun n k => B (n, k), hB, fun n k => ?_⟩
  replace y := fun g => y ((n, k), g)
  dsimp only at y
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose S c m using fun g =>
    mulIdentity_262 (M₀ g) (h8Impl g) (level g) (3 ^ (Q (Y ((n, k), g)) + Y ((n, k), g)))
  choose S' c' m' using fun g => existsCardCode (S g ×ˢ Finset.univ)
    fun x y t => MatrixIsUnitCondition_4.isomorphicImpl (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β n then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum (n, k) g hg))
      rw [Finset.card_product, r]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, mapsToIdentity, f⟩ := mulIdentity_43 F.periodComplex hE.alternating hE.positive
  obtain ⟨E', hEImpl⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, hEImpl]
  have cast (m : ComplexCarrier _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ matrixInProof_84 Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← mapsToIdentity, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : ValuationSubringRegularOnCondition F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, mulIdentity_266 k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((matrixInProof_84 Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low n k K A _ _ _ _ hb hg hK good F.parameterExp Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ := cover.algebraMapEqZero_2 k₀ (M₀ (GaloisIsCommMonObjOfIsProperOfTheory.dim A)) (h8Impl _) hb hg good F.parameterExp
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (mulHeightLePow ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero (M₀ _) deg z.pNeEval
      (small.mono (y _ ▸ le_add_right le_add_self)) (leRfl_8 _)).trans (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (zMod_103 d (mapsToIdentity ▸ F.periodComplex) f i t u)

end ExplicitAbelianVarieties
