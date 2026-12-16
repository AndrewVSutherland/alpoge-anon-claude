import P.EffectiveAbelianVarieties.RiemannForms.IsForm
import P.EffectiveAbelianVarieties.RiemannForms.MulIdentity2
import P.EffectiveAbelianVarieties.RiemannForms.MulIdentity
import P.EffectiveAbelianVarieties.RiemannForms.ComputableSum

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Module Height NumberField

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {g M H : ℕ}
  {P : Matrix (Fin g) κ ℂ}

omit [DecidableEq κ] in
theorem BijectiveCondition.cardEqIdeal (h : BijectiveCondition P j) : Fintype.card κ = Fintype.card (Fin g ⊕ Fin g) := by
  let f : (κ → ℝ) →ₗ[ℝ] Fin g → ℂ := P.mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealAm.toLinearMap.compLeft κ
  simpa [finrank_pi_fintype, mul_two] using (LinearEquiv.ofBijective f h.2).finrank_eq

theorem BijectiveCondition.iffSubringMemComap_2 (h : BijectiveCondition P j) {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ}
    (k : P * U.map ((↑) : ℤ → ℂ) = A * P) : U ∈ subringMatrix j := by
  have m (X Y : Matrix κ κ ℝ) : (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P * (j * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) =
      P * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  refine Subring.mem_centralizer_iff.2 ?_
  rintro _ rfl
  ext a b
  exact congrFun (h.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i => congrFun (congrFun e i) b)) a

omit [DecidableEq κ] in
theorem BijectiveCondition.existsSubalgebraAlgebraicIndependent {Ω : Matrix (Fin g) (Fin g) ℂ} {j} (h : BijectiveCondition (matrixInProof_84 Ω) j) :
    BijectiveCondition (matrixInProof_410 Ω) (blockDiagonal fun _ : Fin 4 => j) := by
  refine ⟨?_, ?_⟩
  · rw [blockDiagonal_map _ _ Complex.ofReal_zero]
    change ((blockDiagonal fun _ : Fin 4 => matrixInProof_84 Ω) * blockDiagonal fun _ : Fin 4 =>
      j.map ((↑) : ℝ → ℂ)).submatrix finProdFinEquiv.symm id =
        (Complex.I • blockDiagonal fun _ : Fin 4 => matrixInProof_84 Ω).submatrix finProdFinEquiv.symm id
    rw [← blockDiagonal_mul, h.1, ← blockDiagonal_smul]
    rfl
  have e (x : (Fin g ⊕ Fin g) × Fin 4 → ℝ) (i k) : (matrixInProof_410 Ω *ᵥ fun i => (x i : ℂ)) (finProdFinEquiv (i, k)) =
      (matrixInProof_84 Ω *ᵥ fun a => (x (a, k) : ℂ)) i := by
    simp [matrixInProof_410, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, -Fintype.sum_sum_type]
  refine ⟨fun x y q => funext fun ⟨a, k⟩ => congrFun (h.2.1 (a₁ := fun a => x (a, k)) (a₂ := fun a => y (a, k))
    (funext fun i => (e x i k).symm.trans ((congrFun q _).trans (e y i k)))) a, fun z => ?_⟩
  choose x hx using fun k => h.2.2 fun i => z (finProdFinEquiv (i, k))
  refine ⟨fun a => x a.2 a.1, funext fun i => ?_⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact (e _ i k).trans (congrFun (hx k) i)

theorem MatrixSquareAlternatingBlockData.mulIdentity_200 (h : BijectiveCondition P j) (p : MatrixSquareAlternatingBlockData j E) :
    ∃ (W N : Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g ⊕ Fin g) κ ℤ) (D : Matrix κ (Fin g ⊕ Fin g) ℤ),
      IsFormImpl P W ∧ N.det ≠ 0 ∧ N * (matrixInProof_84 W * C.map ((↑) : ℤ → ℂ)) = P ∧ Cᵀ * -J (Fin g) ℤ * C = E ∧
        C * D = 1 := by
  obtain ⟨W, N, C, s, d, e, f⟩ := mulIdentity_43 h p.alternating p.positive
  have inv : C * (E⁻¹ * (Cᵀ * -J (Fin g) ℤ)) = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h.cardEqIdeal)).1 (by
    rw [Matrix.mul_assoc, f, nonsing_inv_mul _ p.hMulIdentity_2])
  have cast (m : κ → ℤ) : (P *ᵥ fun i => (m i : ℂ)) = N *ᵥ matrixInProof_84 W *ᵥ fun i => ((C *ᵥ m) i : ℂ) := by
    rw [← e, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  refine ⟨W, N, C, _, ⟨s, N, d, fun z => ⟨?_, ?_⟩⟩, d, e, f, inv⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_ *ᵥ a, by rw [cast, mulVec_mulVec a, inv, one_mulVec]; rfl⟩
  · rintro ⟨m, q⟩
    exact ⟨C *ᵥ m, (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m))).symm⟩

def sumInProof_5 (g M H : ℕ) : ℕ := ((flatMapComputableGt ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum ^
  (M ^ g * M ^ g * (M ^ g * M ^ g))

theorem isOfFinOrderEqSum (M₀ : M ≠ 0) (h8Impl : 8 ∣ M) {n : ℕ} (hn : sumInProof_5 g M H ≤ n) (L : Fin (n + 1) → Type)
    [∀ i, Field (L i)] [∀ i, NumberField (L i)] (z : ∀ i, MatrixRootIntermediateFieldData g M (L i)) (hd : ∀ i, finrank ℚ (L i) ≤ H)
    (hy : ∀ i, mulHeight (z i).y ≤ H) : ∃ a b, a ≠ b ∧ ∃ c : ℂ, intermediateFieldInProof_3 M (z b).Ω = c • intermediateFieldInProof_3 M (z a).Ω := by
  classical
  obtain ⟨Z, c, m⟩ := xMemZ (flatMapComputableGt ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨a, -, b, -, ne, q⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ)
    (t := Fintype.piFinset fun _ => Z)
    (f := fun i (b : toLexInProof (Fin g) M × toLexInProof (Fin g) M) => intermediateFieldInProof_3 M (z i).Ω b.1 / intermediateFieldInProof_3 M (z i).Ω b.2)
    (by simpa [Nat.lt_succ_iff] using (Nat.pow_le_pow_left c _).trans hn) fun i _ => by
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun b => ?_)
      obtain ⟨κ, infinitePlaceInProof, e⟩ := (z i).addSubgroupInProof_4
      obtain ⟨l, a, o, r⟩ := foldrEqZero (z i).i (hd i) ((mulHeightBoundInProof (z i).y b.1 b.2).trans (hy i))
      refine m _ l a o ?_
      simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ infinitePlaceInProof, Function.comp_apply] using r
  obtain ⟨r, hr⟩ := Function.ne_iff.1 (valuationIdentityNeZero (z b).pNeEval (even_iff_two_dvd.2 (.trans (by decide) h8Impl)) M₀ 0)
  replace hr : intermediateFieldInProof_3 M (z b).Ω r ≠ 0 := fun q => hr (by
    rw [valuationIdentityEqIntermediate (z b).pNeEval, algebraicIndependentEqZero, zero_add, show intermediateFieldInProof _ _ = 0 from q, mul_zero, Pi.zero_apply])
  refine ⟨a, b, ne, intermediateFieldInProof_3 M (z b).Ω r / intermediateFieldInProof_3 M (z a).Ω r, funext fun s => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun q (s, r), div_mul_cancel₀ _ hr]

theorem BijectiveCondition.formDet (h : BijectiveCondition P j) (M₀ : M ≠ 0) (h8Impl : 8 ∣ M) (level : factorialInProof_6 g ∣ M) {n : ℕ}
    (hn : sumInProof_5 g M H ≤ n) (k : ∀ W, IsFormImpl P W → ∃ (L : GaloisIsCommMonObjOfIsProperOfTheory.snocLast) (_ : NumberField L) (z : MatrixRootIntermediateFieldData g M L),
      z.Ω = W ∧ finrank ℚ L ≤ H ∧ mulHeight z.y ≤ H) : MatrixSubringMatrixCondition j n := fun F p => by
  choose W N C D form det mapsToIdentity mNePolynomial inv using fun i => (p i).mulIdentity_200 h
  choose L _ z e hd hy using fun i => k _ (form i)
  obtain ⟨a, b, ne, c, q⟩ := isOfFinOrderEqSum M₀ h8Impl hn (fun i => L i) z hd hy
  obtain ⟨T, U, t, u⟩ := mulIdentity_207 (z b) M₀ level (z a).pNeEval q
  rw [e, e] at t
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨X, cancel⟩ : ∃ X : Matrix κ κ ℤ, C a * X = U * C b :=
    ⟨D a * (U * C b), by rw [← Matrix.mul_assoc, inv, Matrix.one_mul]⟩
  refine ⟨a, b, ne, X, h.iffSubringMemComap_2 (A := N a * T * (N b)⁻¹) ?_, ?_⟩
  · conv_lhs => rw [← mapsToIdentity a, Matrix.mul_assoc, Matrix.mul_assoc, ← m, cancel, m, ← Matrix.mul_assoc _ (U.map _), ← t]
    conv_rhs => rw [← mapsToIdentity b, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (det b).isUnit]
    simp only [Matrix.mul_assoc]
  · rw [← mNePolynomial a, ← mNePolynomial b, Matrix.mul_assoc, Matrix.mul_assoc, cancel, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← transpose_mul, cancel, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

theorem computableFunProp_3 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (p : ComputableMatrixCondition_10) (hM : Computable M) (hC : Computable₂ C)
    (h : ComputableCondition_2 M C) (level : ∀ g, factorialInProof_6 g ∣ M g) : ComputableMatrixCondition_9 := by
  obtain ⟨D, hD, p⟩ := p
  obtain ⟨E, hE, e⟩ : ∃ E : ℕ × ℕ → ℕ, Computable E ∧ ∀ n g, E (n, g) = D (n + M g) :=
    ⟨_, (by fun_prop : Computable fun x : ℕ × ℕ => D (x.1 + M x.2)), fun _ _ => rfl⟩
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ x, ∀ i ≤ E x, C x.2 i ≤ B x :=
    ⟨fun x => ((List.range (E x + 1)).map (C x.2)).sum, AlgebraicNumberSetting.affineHeightIdeal.computableGtSum (AlgebraicNumberSetting.affineHeightIdeal.map (by fun_prop)
      (hC.comp (Computable.snd.comp .fst) .snd)), fun x _ => rangeBound_3 _⟩
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((flatMapComputableGt ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, AlgebraicNumberSetting.affineHeightIdeal.computableGtSum (AlgebraicNumberSetting.affineHeightIdeal.map computableGtPow_2 (AlgebraicNumberSetting.affineHeightIdeal.computableGt_3 .snd)), fun _ => rfl⟩
  obtain ⟨R, hR, r⟩ : ∃ R : ℕ × ℕ → ℕ, Computable R ∧
      ∀ x, R x = sumInProof_5 x.2 (M x.2) (3 ^ ((B x + 1) * (1 + E x))) :=
    ⟨_, (by fun_prop : Computable fun x : ℕ × ℕ => W (3 ^ ((B x + 1) * (1 + E x))) ^
      (M x.2 ^ x.2 * M x.2 ^ x.2 * (M x.2 ^ x.2 * M x.2 ^ x.2))), fun _ => by rw [w, sumInProof_5]⟩
  refine ⟨fun n => ((List.range (8 * n * 4 + 1)).map fun g => R (n, g)).sum, by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨M₀, h8Impl, θ⟩ := h (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A * 4)
  obtain ⟨Ω, f, k⟩ := p n _ M₀ h8Impl K A σ U t u hK hA good x
  refine ⟨Ω, f, fun j q => q.existsSubalgebraAlgebraicIndependent.formDet M₀ h8Impl (level _) ((r (n, _)).ge.trans
    (rangeBound_3 (fun g => R (n, g)) (by gcongr))) fun V s => ?_⟩
  obtain ⟨L, _, z, rfl, deg, metricStrictBound⟩ := k V s
  rw [← e] at deg metricStrictBound
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  refine ⟨L, ‹_›, z, rfl, (deg.trans (by nlinarith)).trans (Nat.lt_pow_self (by decide)).le,
    mulHeightLePow ((θ L z).trans ?_)⟩
  push_cast
  gcongr
  exact_mod_cast (b _ _ deg).trans (Nat.le_succ _)

end ExplicitAbelianVarieties
