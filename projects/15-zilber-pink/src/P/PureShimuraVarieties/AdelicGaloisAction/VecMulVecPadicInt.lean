import P.PadicFrobeniusMethod.FrobeniusEigenvalues.ConjPowSpectrum
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix
import P.PureShimuraVarieties.AdelicGaloisAction.DenMapMulVec

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.FlipClosedCondition.K
open Matrix Polynomial PureShimura.L
open Lie (colIdentity IsUnitCondition)
open NormedSpace (exp)
open PadicPlaces (addSubmonoidInProof intermediateFieldMatrix)
open SpecialPointFrobenius (submoduleMatrix_2)
variable {n m : ℕ} {D D₁ : Dt} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem valuationPrimesMulVecLin (h : y ∈ D.X) : ∃ U, D.valuationPrimes U y ∧ U ≤ D.subDep y ∧ D.aevalEqPolynomial (D.subDep y) ≤ U := by
  obtain ⟨U, s, a, b⟩ : ∃ U, D.Sub U ∧ submoduleInProof_2 (D.subDep y) ⊓ D.pp y ≤ submoduleInProof_2 U ∧ ∀ V, D.Sub V → submoduleInProof_2 (D.subDep y) ⊓ D.pp y ≤ submoduleInProof_2 V → U ≤ V :=
    ⟨sInf {V | D.Sub V ∧ submoduleInProof_2 (D.subDep y) ⊓ D.pp y ≤ submoduleInProof_2 V}, subSInf fun _ => And.left, fun _ c => submoduleIff_9.2 fun _ d => d.2 c,
      fun V c d => sInf_le ⟨c, d⟩⟩
  have le := b _ (subDep_2 h).2.1 inf_le_left
  have c : ∀ x ∈ D.subDep y, ad D.L ℝ y *ᵥ isAdicCompleteIdeal x ∈ submoduleInProof_2 U := fun x k => a ⟨(submoduleSpanInduction (subDep_2 h)).2.2 x k, _, rfl⟩
  have e : ∀ w, w ∈ AdelicGaloisAction.matrixInProof_96 D (D.subDep y) U ↔ ∀ x ∈ D.subDep y, ad D.L ℚ w *ᵥ x ∈ U := fun w => by simp [AdelicGaloisAction.matrixInProof_96, mulVecDotProductEq w]
  refine ⟨U, ⟨⟨h, s, fun x k => c x (le k)⟩, fun V d f => b V d ((le_inf a inf_le_right).trans f)⟩, le, Submodule.span_le.2 ?_⟩
  rintro _ ⟨x, k, x', k', rfl⟩
  refine (e x).1 ((show D.subDep y ≤ AdelicGaloisAction.matrixInProof_96 D (D.subDep y) U from sInf_le ⟨fun w p w' p' => (e _).2 fun z q => ?_, toRMemSubmodule.2 fun φ => (e _).2 fun z q =>
    matrixIdentityMapNegEq φ y z ▸ toRMemSubmodule.1 (c z q) φ⟩) k) x' k'
  rw [mulIdentity_3, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem ((e w).1 p _ (le ((e w').1 p' z q))) ((e w').1 p' _ (le ((e w).1 p z q)))
theorem prodEqZero {l : ℕ} [Fact l.Prime] (j : ℚ_[l] →+* ℂ) {u : ℕ → FlipCondition n ℤ} {v : ℕ → FlipCondition m ℤ} {a : FlipCondition n ℤ_[l]} {b : FlipCondition m ℤ_[l]} {α β}
    (h : SrcSubMembershipConstSrcData u v α β) (p : ∀ j i i', (l : ℤ_[l]) ^ j ∣ a i i' - u (l ^ j) i i') (q : ∀ j i i', (l : ℤ_[l]) ^ j ∣ b i i' - v (l ^ j) i i') :
    monotoneAffineHeight j b * idealEqFinrank α = idealEqFinrank β * monotoneAffineHeight j a := by
  obtain ⟨d, A, B, d0, e, f, c⟩ := h
  have k : b * A.map Int.cast = B.map Int.cast * a := Matrix.ext fun i i' => sub_eq_zero.1 (by_contra fun z => by
    obtain ⟨s, t⟩ := FiniteMultiplicity.of_not_isUnit PadicInt.p_nonunit z
    have := dvd_sub (dvd_add (Int.cast_dvd_cast (α := ℤ_[l]) _ _ (c _ (pow_pos (NeZero.pos l) (s + 1)) i i')) (by
      exact_mod_cast Finset.dvd_sum (s := .univ) fun r _ => (q (s + 1) i r).mul_right (A r i')))
      (by exact_mod_cast Finset.dvd_sum (s := .univ) fun r _ => (p (s + 1) r i').mul_left (B i r))
    exact t (show _ ∣ ∑ r, b i r * A r i' - ∑ r, B i r * a r i' by simpa [Matrix.mul_apply, mul_sub, sub_mul] using this))
  have g : ∀ {A : Matrix (Fin m) (Fin n) ℤ} {α}, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α →
      (A.map Int.cast).map (j.comp PadicInt.Coe.ringHom) = (d : ℂ) • idealEqFinrank α := fun e => Matrix.ext fun i i' => by
    simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i i')
  replace k := Matrix.map_mul.symm.trans ((congrArg (Matrix.map · (j.comp PadicInt.Coe.ringHom)) k).trans Matrix.map_mul)
  rw [g e, g f, Matrix.mul_smul, Matrix.smul_mul] at k
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') k
theorem aevalIdentity_243 (Q : addSubmonoidInProof m ℂ) (X : Matrix (Fin m) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin m) ℂ) : 
    ∃ Q', ∀ g : FlipCondition n ℂ, polynomialEqMvPolynomial Q' g = polynomialEqMvPolynomial Q (X * g * Y) :=
  ⟨Q.aeval fun i => ∑ b, (∑ a, .C (X i.1 a) * .X (a, b)) * .C (Y b i.2), fun g => (MvPolynomial.comp_aeval_apply _
    (MvPolynomial.aeval _) Q).trans (congrArg (Q.eval ·) (funext fun i => by simp [Matrix.mul_apply]))⟩
theorem mvPolynomialEqT {α : Matrix (Fin m) (Fin n) ℚ} (h : Function.Injective α.mulVec) : ∃ β : Matrix (Fin n) (Fin m) ℚ, β * α = 1 :=
  let ⟨f, e⟩ := (toLin' α).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  ⟨LinearMap.toMatrix' f, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', e, toLin'_one])⟩
theorem castEqMatrix {k : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) (β : Matrix (Fin n) (Fin k) ℚ) : idealEqFinrank (α * β) = idealEqFinrank α * idealEqFinrank β :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem singleIdentity_4 : idealEqFinrank (1 : FlipCondition n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrixIdentity_1145 (α : Matrix (Fin m) (Fin n) ℚ) (y : MatrixMvPolynomialCondition n ℝ) : idealEqFinrank α *ᵥ evalGtIdentity y = evalGtIdentity (matrixInProof_4 α *ᵥ y) :=
  (mulVec_smul _ _ _).trans (congrArg _ (funext fun i => by simp [mulVec, dotProduct, comapIdentity, matrixInProof_4]))
theorem differentialEqAevalAeval {φ : Matrix (Fin D.n) (Fin D₁.n) ℂ} (h : ∀ x, φ * ad D₁.L ℂ x = ad D.L ℂ (φ *ᵥ x) * φ) {c : MatrixMvPolynomialCondition D.n ℂ}
    (z : ad D.L ℂ c * φ = 0) {x x' : MatrixMvPolynomialCondition D₁.n ℂ} (a : MvPolynomialIdealCondition D.L (φ *ᵥ x + c)) (k : numberFieldHeight (colIdentity D₁.L ℂ) x x') : ∃ l : List (MatrixMvPolynomialCondition D.n ℂ),
      (∀ Z ∈ l, (∃ w, Z = φ *ᵥ w) ∧ ad D.L ℂ Z ^ 3 = 0) ∧ IsUnitCondition D.L (l.map D.e2).prod ∧ (l.map D.e2).prod *ᵥ (φ *ᵥ x + c) = φ *ᵥ x' + c := by
  have s : ∀ a b, φ *ᵥ a + c - (φ *ᵥ b + c) = φ *ᵥ (a - b) := fun a b => by rw [add_sub_add_right_eq_sub, mulVec_sub]
  have b : ∀ a b, colIdentity D.L ℂ (φ *ᵥ a + c) (φ *ᵥ b + c) = φ *ᵥ colIdentity D₁.L ℂ a b := fun a b => by
    rw [colIdentity, colIdentity, addIdentity_2, add_mulVec, mulVec_add, mulVec_add, mulVecDotProductEq _ c, valueEqZero_5]
    simp only [mulVec_mulVec, z, h, zero_mulVec, neg_zero, add_zero]
  induction k with
  | refl => exact ⟨[], by simp, ⟨isUnit_one, fun x => by simp⟩, one_mulVec _⟩
  | @tail _ q k e i =>
    obtain ⟨l, l1, l2Impl, expLeNorm⟩ := i
    obtain ⟨Z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := valuationStrictBound (y := φ *ᵥ q + c) (traceIdentity_13 (ofRealIdentity_17 (φ *ᵥ · + c) _ s b k) a).1
      (by rw [b, s, s]; exact e.imp (congrArg _) (congrArg _))
    exact ⟨Z :: l, List.forall_mem_cons.2 ⟨⟨z1Impl.elim (fun e => ⟨_, e.trans (s _ _)⟩) fun e => ⟨_, e.trans (s _ _)⟩, z2Impl⟩, l1⟩,
      ⟨(IsUnit.of_mul_eq_one _ (mulEqOne_59 z2Impl)).mul l2Impl.1, (powThreeMulVecMulVec z2Impl).mul l2Impl.2⟩, (mulVec_mulVec _ _ _).symm.trans (expLeNorm ▸ powMemAddSubmonoid.symm)⟩

theorem htjImpl : SubgroupZModCondition_7 := fun _ _ evalEqSum factorialBound _ pderivGtCountableRange denseInProof_3 hul S ht D y k hk l _ j => by
  obtain ⟨_, t, u1, primrecGtUnpair⟩ := valuationPrimesMulVecLin hk.1
  obtain ⟨D₁, φ, pderivGt, i, rfl⟩ := pderivGtCountableRange.1 D _ y t
  obtain ⟨D', α, U₀, ho, i', ⟨s1, E, p, s2, s3Impl⟩, m, existsMatrix⟩ := hul D₁ pderivGt.1
  obtain ⟨r₀, _, r2, smImpl⟩ := factorialBound D' U₀ ⟨s1, E, p, s2, s3Impl⟩
  have y0Impl := ho.2 _ pderivGt.1.1.1
  obtain ⟨a1, a2⟩ := pderivGtCountableRange.2 D₁ D (S.C _) (S.C _) φ _ y pderivGt
  obtain ⟨a3, a4Impl⟩ := pderivGtCountableRange.2 D₁ D' (S.C _) (S.C _) α D₁.y₀ _ ⟨pderivGt.1, y0Impl, fun x _ => ⟨fun x' _ => by
    rw [mulVec_mulVec, ho.1, mulVec_mulVec], by rw [← matrixIdentity_8, mulVec_mulVec, mulVec_mulVec, matrixIdentity_14 ho]; rfl⟩⟩
  obtain ⟨k₁, l1, h1⟩ := (a2 k).1 i hk
  obtain ⟨k₂, l2Impl, h2⟩ := (a4Impl k₁).2 ho rfl h1
  obtain ⟨h', c', hu⟩ := ht D' ⟨E, p, s2⟩ r₀ r2 _ k₂ (smImpl _ y0Impl (submoduleIffMatrix.1 (toRMemSubmodule.2 fun _ => m _))) h2 l j
  obtain ⟨ρ, b1Impl, -⟩ := denseInProof_3 D _ k y l hk
  obtain ⟨ρ₁, b2Impl, -⟩ := denseInProof_3 D₁ _ k₁ _ l h1
  obtain ⟨ψ, e1⟩ := mvPolynomialEqT i
  obtain ⟨β, e2⟩ := mvPolynomialEqT i'
  replace e2 := (castEqMatrix _ _).symm.trans ((congrArg idealEqFinrank e2).trans singleIdentity_4)
  have hα : ∀ x, idealEqFinrank α * ad D₁.L ℂ x = ad D'.L ℂ (idealEqFinrank α *ᵥ x) * idealEqFinrank α := mapMatrixInProof (Rat.castHom ℂ) ho.1
  have hφ : ∀ x, idealEqFinrank φ * ad D₁.L ℂ x = ad D.L ℂ (idealEqFinrank φ *ᵥ x) * idealEqFinrank φ := mapMatrixInProof (Rat.castHom ℂ) fun x => ext_iff_mulVec.2 fun x' => by
    rw [← mulVec_mulVec, (pderivGt.2.2 x trivial).1 x' trivial, mulVec_mulVec]
  have g : ∀ σ a, submoduleMatrix_2 k₂ σ → intermediateFieldMatrix (S.C D') σ _ _ a → monotoneAffineHeight j a * idealEqFinrank α = idealEqFinrank α * monotoneAffineHeight j (ρ₁ σ) ∧ monotoneAffineHeight j (ρ σ) * idealEqFinrank φ = idealEqFinrank φ * monotoneAffineHeight j (ρ₁ σ) :=
    fun σ a f ⟨w, p, q⟩ =>
      let ⟨_, p1, q1Impl⟩ := ((b2Impl σ fun z h => f z (l2Impl h)).1 _).2 rfl
      let ⟨_, p2, q2Impl⟩ := ((b1Impl σ fun z h => f z (l2Impl (l1 h))).1 _).2 rfl
      ⟨prodEqZero j (a3 _ _ _ p1 p) q1Impl q, prodEqZero j (a1 _ _ _ p1 p2) q1Impl q2Impl⟩
  have lin : ∀ X Y Z : FlipCondition D'.n ℂ, (∀ σ a, submoduleMatrix_2 k₂ σ → intermediateFieldMatrix (S.C D') σ _ _ a → X * monotoneAffineHeight j a * Y = Z) → X * ad D'.L ℂ h' * Y = 0 :=
    fun X Y Z h => by
      have k : ∀ z, z ≠ 0 → X * residueIdentity (ad D'.L ℂ h') z * Y = Z := fun z z0 => Matrix.ext fun a b => by
        obtain ⟨Q, e⟩ := aevalIdentity_243 (.X (a, b) - .C (Z a b)) X Y
        simpa [polynomialEqMvPolynomial, sub_eq_zero] using (e _).symm.trans (hu Q (fun σ a f m => by rw [e, h σ a f m]; simp [polynomialEqMvPolynomial]) z z0)
      have := sub_eq_zero.2 ((k 2 two_ne_zero).trans (k 2⁻¹ (inv_ne_zero two_ne_zero)).symm)
      rwa [← sub_mul, ← mul_sub, show residueIdentity _ 2 - residueIdentity _ 2⁻¹ = (3 / 2 : ℂ) • ad D'.L ℂ h' by simp only [residueIdentity, inv_inv]; module,
        mul_smul_comm, smul_mul_assoc, smul_eq_zero_iff_right (by norm_num)] at this
  have n1 : ad D'.L ℂ h' * idealEqFinrank α = idealEqFinrank α * (idealEqFinrank β * ad D'.L ℂ h' * idealEqFinrank α) := by
    have := congrArg (· * idealEqFinrank α) (lin (1 - idealEqFinrank α * idealEqFinrank β) (idealEqFinrank α * idealEqFinrank β) 0 fun σ a f m => by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (idealEqFinrank α), (g σ a f m).1, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc _ (idealEqFinrank β), e2]
      simp)
    simpa only [Matrix.mul_assoc, e2, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.zero_mul, sub_eq_zero] using this
  obtain ⟨h, submoduleGt_4⟩ := existsIsUnitTraceLinearMap D₁.mem (δ := idealEqFinrank β * ad D'.L ℂ h' * idealEqFinrank α) fun x => by
    generalize idealEqFinrank β * ad D'.L ℂ h' * idealEqFinrank α = δ at n1
    have : idealEqFinrank α * ad D₁.L ℂ (δ *ᵥ x) = idealEqFinrank α * (δ * ad D₁.L ℂ x - ad D₁.L ℂ x * δ) := by
      rw [hα, mulVec_mulVec, ← n1, ← mulVec_mulVec, mulIdentity_3, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, n1, ← hα,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, n1, ← hα, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    simpa only [← Matrix.mul_assoc, e2, one_mul] using congrArg (idealEqFinrank β * ·) this
  rw [submoduleGt_4] at n1
  have c := existsMatrix _ h h' (matrixIdentity_1145 α _ ▸ rootSmulPow (connectedComponentIn_subset _ _ y0Impl)) (matrixIdentity_1145 α _ ▸ c') n1 fun b z => by
    refine (Submodule.span_le (p := LinearMap.ker (ad D'.L ℂ h').mulVecLin)).2 ?_ ((submoduleIff_3
      (U := D'.cenImpl (LinearMap.range α.mulVecLin))).2 fun f => cenIff.2 ?_)
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨d, B, -, d0, e, -⟩ := AdelicGaloisAction.existsElimInl x x
      have e' : (vecMulVec B 1).map (Int.cast : ℤ → ℚ) = (d : ℚ) • vecMulVec x (1 : MatrixMvPolynomialCondition D'.n ℚ) := Matrix.ext fun s t => by
        simpa [vecMulVec, zeroLocusGt] using congrFun e s
      have hB := submoduleIff_4.1 (submoduleMembership (e ▸ Submodule.smul_mem _ _ a : zeroLocusGt B ∈ _)) (matrixInProof_4 α *ᵥ D₁.y₀)
        (submoduleIffMatrix.1 (toRMemSubmodule.2 fun _ => LinearMap.mem_range_self _ _))
      have := lin 1 (idealEqFinrank (vecMulVec x 1)) _ fun σ a f ⟨w, p, q⟩ => (congrArg (· * _) (one_mul _)).trans (prodEqZero j (u := 1) (a := 1)
        ⟨d, _, _, d0, e', e', fun N inlInr_2 s t => by
          rw [Pi.one_apply, mul_one]
          simpa [Matrix.mul_apply, vecMulVec, mulVec, dotProduct] using evalEqSum D' _ σ _ w p B hB N s inlInr_2⟩
        (fun _ s t => by simp [one_apply]) q)
      rw [one_mul] at this
      exact funext fun s => by simpa [Matrix.mul_apply, vecMulVec, mulVec, dotProduct] using congrFun₂ this s s
    rintro _ ⟨x, rfl⟩
    have := congrArg (· *ᵥ fun i => (x i : ℂ)) z
    simp only [← mulVec_mulVec, mulVecDotProductEq b, zero_mulVec, neg_eq_zero] at this
    rw [show ad D'.L ℂ _ = idealEqFinrank (ad D'.L ℚ (α *ᵥ x)) from Matrix.ext fun s t => by simp [ad, Matrix.sum_apply, mulVec, dotProduct]] at this
    exact funext fun s => by simpa [mulVec, dotProduct, ← Rat.smul_def] using congrArg f (congrFun this s)
  have z : ad D.L ℂ (evalGtIdentity y - idealEqFinrank φ *ᵥ evalGtIdentity D₁.y₀) * idealEqFinrank φ = 0 := by
    rw [subIdentity, Matrix.sub_mul, ← hφ, evalGtIdentity, evalGtIdentity, matrixMapSmulEq, matrixMapSmulEq, Matrix.smul_mul, Matrix.mul_smul,
      comapIdentityEqOfRealHom, comapIdentityEqOfRealHom, sub_eq_zero]
    refine congrArg _ (Matrix.ext fun s t => ?_)
    simpa [Matrix.mul_apply, mulVec, dotProduct, isAdicCompleteIdeal, matrixInProof_4, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)] using
      congrArg Complex.ofReal (congrFun (pderivGt.2.2 (Pi.single t 1) trivial).2 s)
  obtain ⟨w, w1Impl, w2Impl, submoduleExpSym⟩ := differentialEqAevalAeval (φ := idealEqFinrank φ) hφ z (by rw [add_sub_cancel]; exact rootSmulPow (connectedComponentIn_subset _ _ hk.1)) c
  rw [add_sub_cancel] at submoduleExpSym
  refine ⟨_, w.get, _, fun s => (w1Impl _ (w.get_mem s)).imp_left ?_, rfl, fun A Q a q x x0 => ?_⟩
  · rintro ⟨v, e⟩
    rw [e, mulVec_eq_sum]
    exact sum_mem fun t _ => (op_smul_eq_smul (v t) ((idealEqFinrank φ)ᵀ t)).symm ▸ Submodule.smul_mem _ (v t) (Submodule.subset_span
      ⟨_, submoduleMembership (u1 ⟨Pi.single t 1, rfl⟩), funext fun r => by simp [comapIdentity, isAdicCompleteIdeal]⟩)
  obtain ⟨B, rfl⟩ : ∃ B, A = φ * B := ⟨ψ * A, ext_iff_mulVec.2 fun v => by
    obtain ⟨v', e⟩ := primrecGtUnpair (a v)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVecLin_apply, mulVec_mulVec v' ψ, e1, one_mulVec]⟩
  obtain ⟨Q', e⟩ := aevalIdentity_243 Q (idealEqFinrank φ * idealEqFinrank β) (idealEqFinrank α * idealEqFinrank B)
  have k : ∀ {X : FlipCondition D'.n ℂ} {Y : FlipCondition D₁.n ℂ}, X * idealEqFinrank α = idealEqFinrank α * Y → idealEqFinrank φ * idealEqFinrank β * X * (idealEqFinrank α * idealEqFinrank B) = idealEqFinrank φ * Y * idealEqFinrank B := fun h => by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (idealEqFinrank α), h, ← Matrix.mul_assoc, Matrix.mul_assoc _ (idealEqFinrank β), e2, Matrix.mul_one]
  rw [List.ofFn_comp' w.get, List.ofFn_get, show 1 + _ + _ = residueIdentity (ad D.L ℂ (evalGtIdentity y)) x by
    simp only [residueIdentity, Dt.natDegreeNeEval_2, Dt.pm, Dt.ofRealIdentity_2, evalGtIdentity, matrixMapSmulEq, _root_.smul_pow, neg_sq, Complex.I_sq]; module, ← residueIdentityIdentity (w2Impl.2 _).symm,
    mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 w2Impl.1), submoduleExpSym, castEqMatrix, ← Matrix.mul_assoc,
    residueIdentityIdentity (B := ad D₁.L ℂ h) (by rw [addIdentity_2, Matrix.add_mul, z, add_zero]; exact (hφ h).symm), ← k (residueIdentityIdentity n1 x), ← e]
  refine hu Q' (fun σ b f m => ?_) x x0
  rw [e, k (g σ b f m).1, ← (g σ b f m).2, Matrix.mul_assoc, ← castEqMatrix]
  exact q σ _ (fun z h => f z (l2Impl (l1 h))) (((b1Impl σ fun z h => f z (l2Impl (l1 h))).1 _).2 rfl)

end PureShimura.FlipClosedCondition.K
