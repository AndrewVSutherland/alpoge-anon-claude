import P.PureShimuraVarieties.AdelicGaloisAction.StarMemSInf
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
variable {n m k : ℕ} {L : LieLattice n} {L' : LieLattice m}

def adjoinEqA (x : MatrixMvPolynomialCondition n ℤ) : MatrixMvPolynomialCondition n ℂ := fun i => x i
def idealEqFinrank (x : MatrixMvPolynomialCondition n ℚ) : MatrixMvPolynomialCondition n ℂ := fun i => x i
def matrixInProof_49 (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℂ := M.map Int.cast
section
variable (σ : valuationSubringArithmeticAction) (M : Matrix (Fin m) (Fin n) ℤ)
theorem mulVecDotProductEq_8 (x y : MatrixMvPolynomialCondition n ℤ) : adjoinEqA (ad L ℤ x *ᵥ y) = B L (adjoinEqA x) (adjoinEqA y) := funext fun i => by
  simp only [adjoinEqA, fderivIdentityEvalEq, ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]
theorem mulVecDotProductEq_4 (x y : MatrixMvPolynomialCondition n ℚ) : idealEqFinrank (ad L ℚ x *ᵥ y) = B L (idealEqFinrank x) (idealEqFinrank y) := funext fun i => by
  simp [idealEqFinrank, fderivIdentityEvalEq, ad, mulVec, dotProduct, Matrix.sum_apply]
theorem mulIdentity_14 (x : MatrixMvPolynomialCondition n ℤ) : adjoinEqA (M *ᵥ x) = matrixInProof_49 M *ᵥ adjoinEqA x := funext fun i => by simp [adjoinEqA, matrixInProof_49, mulVec, dotProduct]
theorem castEqMatrix (x : MatrixMvPolynomialCondition n ℚ) : idealEqFinrank (M.map Int.cast *ᵥ x) = matrixInProof_49 M *ᵥ idealEqFinrank x := funext fun i => by simp [idealEqFinrank, matrixInProof_49, mulVec, dotProduct]
theorem comapIdentityEqMatrix_2 (x : MatrixMvPolynomialCondition n ℝ) : comapIdentity (matrixInProof_65 M *ᵥ x) = matrixInProof_49 M *ᵥ comapIdentity x := funext fun i => by simp [comapIdentity, matrixInProof_65, matrixInProof_49, mulVec, dotProduct]
theorem mapIntCastMapRatCastEq (x : MatrixMvPolynomialCondition n ℤ) : S σ (adjoinEqA x) = adjoinEqA x := funext fun _ => map_intCast σ _
theorem mapRatCastMatrixEq (x : MatrixMvPolynomialCondition n ℚ) : S σ (idealEqFinrank x) = idealEqFinrank x := funext fun _ => map_ratCast σ _
theorem matrixIdentity_326 (x : MatrixMvPolynomialCondition n ℂ) : S σ (matrixInProof_49 M *ᵥ x) = matrixInProof_49 M *ᵥ S σ x :=
  (mulVecDotProductEq_5 σ x _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_intCast σ _))
theorem singleIdentity_12 (i : Fin n) : adjoinEqA (Pi.single i 1) = Pi.single i 1 := funext fun j => by simp [adjoinEqA, Pi.single_apply]
theorem singleIdentity_4 (i : Fin n) : idealEqFinrank (Pi.single i 1) = Pi.single i 1 := funext fun j => by
  by_cases h : j = i <;> simp [idealEqFinrank, Pi.single_apply, h]
theorem injectiveInProof_12 : Function.Injective (idealEqFinrank (n := n)) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
theorem subalgebraInProof.matrixInProof_49 {E : IntermediateField ℚ ℂ} {x : MatrixMvPolynomialCondition n ℂ} (h : subalgebraInProof E x) : subalgebraInProof E (matrixInProof_49 M *ᵥ x) := fun i =>
  show ∑ j, (M i j : ℂ) * x j ∈ E from sum_mem fun j _ => mul_mem (intCast_mem E _) (h j)
theorem wMembership_3 {Θ : Matrix (Fin m) (Fin n) ℂ} {W : Submodule ℂ (MatrixMvPolynomialCondition m ℂ)} (h : ∀ j, Θ *ᵥ Pi.single j 1 ∈ W) (x : MatrixMvPolynomialCondition n ℂ) :
    Θ *ᵥ x ∈ W := by
  rw [pi_eq_sum_univ' x, mulVec_sum]
  exact sum_mem fun j _ => by rw [mulVec_smul]; exact W.smul_mem _ (h j)
end

theorem weierstrassPIdentity {Λ : Submodule ℤ (MatrixMvPolynomialCondition m ℂ)} (fg : Λ.FG) (s : ∀ x ∈ Λ, ∀ y ∈ Λ, B L' x y ∈ Λ) :
    ∃ (n : ℕ) (L : LieLattice n) (Θ : Matrix (Fin m) (Fin n) ℂ), (Function.Injective fun x => Θ *ᵥ adjoinEqA x) ∧
      (∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ adjoinEqA x = v) ∧ ∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y) := by
  have : Module.Finite ℤ Λ := Module.Finite.iff_fg.2 fg
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) ℤ Λ) := ⟨_, ⟨Module.finBasis ℤ Λ⟩⟩
  let Θ : Matrix (Fin m) (Fin n) ℂ := of fun i j => (b j).1 i
  have hΘ : ∀ x, Θ *ᵥ adjoinEqA x = (b.equivFun.symm x).1 := fun x => funext fun i => by simp [Θ, adjoinEqA, mulVec, dotProduct, mul_comm]
  have inj : Function.Injective fun x => Θ *ᵥ adjoinEqA x := fun x y e =>
    b.equivFun.symm.injective (Subtype.ext ((hΘ x).symm.trans (e.trans (hΘ y))))
  have la : ∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ adjoinEqA x = v := fun v => ⟨fun a => ⟨b.equivFun ⟨v, a⟩, by
    rw [hΘ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [← e, hΘ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la _).1 (s _ (b i).2 _ (b j).2)
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin n → FlipCondition n ℤ, (∀ i k j, c i k j = w i j k) ∧ ∀ i, Θ * matrixInProof_49 (c i) = ad L' ℂ (b i).1 * Θ :=
    ⟨fun i => of fun k j => w i j k, fun _ _ _ => rfl, fun i => Matrix.ext fun p j => congrFun (hw i j) p⟩
  have smImpl : ∀ x : MatrixMvPolynomialCondition n ℂ, Θ * ∑ i, x i • matrixInProof_49 (c i) = ad L' ℂ (Θ *ᵥ x) * Θ := fun x => by
    rw [show Θ *ᵥ x = ∑ i, x i • (b i).1 from funext fun i => by simp [Θ, mulVec, dotProduct, mul_comm]]
    simp only [sumIdentity_2, matrixMapSmulEq, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, c2]
  have can : ∀ M N : FlipCondition n ℤ, Θ * matrixInProof_49 M = Θ * matrixInProof_49 N → M = N := fun M N e => Matrix.ext fun k j =>
    congrFun (inj (a₁ := fun k => M k j) (a₂ := fun k => N k j) (funext fun p => congrFun (congrFun e p) j)) k
  refine ⟨n, ⟨c, fun i j k => ?_, fun i j => can _ _ ?_⟩, Θ, inj, la, fun x y => ?_⟩
  · rw [c1, c1]
    exact congrFun (inj (show Θ *ᵥ adjoinEqA (w i j) = Θ *ᵥ adjoinEqA (-w j i) by
      rw [show adjoinEqA (-w j i) = -adjoinEqA (w j i) from funext fun _ => Int.cast_neg _, mulVec_neg, hw, hw, evalEqCoeff_2])) k
  · rw [show matrixInProof_49 (∑ k, c i k j • c k) = ∑ k, adjoinEqA (w i j) k • matrixInProof_49 (c k) from Matrix.ext fun p q => by
      simp only [matrixInProof_49, adjoinEqA, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, ← c1 i _ j], show matrixInProof_49 (c i * c j - c j * c i) = matrixInProof_49 (c i) * matrixInProof_49 (c j) - matrixInProof_49 (c j) * matrixInProof_49 (c i) from
      Matrix.ext fun p q => by simp [matrixInProof_49, mul_apply], smImpl, hw, fderivIdentityEvalEq, mulIdentity_3, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [fderivIdentityEvalEq, fderivIdentityEvalEq, mulVec_mulVec y, mulVec_mulVec y, ← smImpl]; rfl
theorem algebraMapLeMul {Θ : Matrix (Fin m) (Fin n) ℂ} (ψ : MatrixMvPolynomialCondition k ℂ →ₗ[ℂ] MatrixMvPolynomialCondition m ℂ) (h : ∀ j, ∃ x, Θ *ᵥ adjoinEqA x = ψ (Pi.single j 1)) :
    ∃ M : Matrix (Fin n) (Fin k) ℤ, ∀ x, Θ *ᵥ matrixInProof_49 M *ᵥ x = ψ x := by
  choose w hw using h
  refine ⟨of fun i j => w j i, LinearMap.congr_fun (f := Θ.mulVecLin ∘ₗ (matrixInProof_49 _).mulVecLin) ((Pi.basisFun ℂ _).ext fun j => ?_)⟩
  rw [Pi.basisFun_apply, ← hw]
  exact congrArg (Θ *ᵥ ·) (mulVec_single_one _ j)

theorem aIdentity_6 (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) {c : ℂ} (h : ∀ σ : valuationSubringArithmeticAction, σ c = c) : ∃ q : ℚ, (q : ℂ) = c := by
  obtain ⟨-, a, b⟩ := a2 (Rat.castHom ℂ).fieldRange (Set.countable_range (Rat.castHom ℂ)).to_subtype
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, -, rfl⟩; exact h σ))
  have x : ∀ i, IsAlgebraic (Rat.castHom ℂ).fieldRange (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, -, -, ⟨L, _, l1, l2Impl⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨⟨_, q, rfl⟩, e⟩ := IntermediateField.mem_bot.1 (l2Impl 0 1)
  exact ⟨q, e.trans (div_one c)⟩
theorem den (q : MatrixMvPolynomialCondition n ℚ) : ∃ (d : ℤ) (x : MatrixMvPolynomialCondition n ℤ), d ≠ 0 ∧ zeroLocusGt x = (d : ℚ) • q ∧ adjoinEqA x = (d : ℂ) • idealEqFinrank q := by
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose x hx using h
  have : ∀ i, (x i : ℚ) = d * q i := fun i => (hx i).trans (zsmul_eq_mul _ _)
  exact ⟨d, x, nonZeroDivisors.ne_zero hd, funext this, funext fun i => show (x i : ℂ) = d * q i by exact_mod_cast this i⟩
theorem algebraMapIdentity_4 (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) {Θ : Matrix (Fin m) (Fin n) ℂ} (inj : Function.Injective fun x => Θ *ᵥ adjoinEqA x) (v : MatrixMvPolynomialCondition n ℂ)
    (h : ∀ σ, Θ *ᵥ S σ v = 0) : v = 0 := by
  classical
  induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
  subst hn
  refine funext fun k => by_contra fun (d : v k ≠ 0) => ?_
  have a : ∀ ρ, S ρ ((v k)⁻¹ • v) - (v k)⁻¹ • v = 0 := fun ρ => by
    refine ih _ ?_ _ (fun σ => ?_) rfl
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i a => ?_).2 ⟨k, by simpa using d, fun z => ?_⟩)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ i, fun z => (Finset.mem_filter.1 a).2
        (show ρ ((v k)⁻¹ * v i) - (v k)⁻¹ * v i = 0 by simp [z])⟩
    · exact (Finset.mem_filter.1 z).2 (show ρ ((v k)⁻¹ * v k) - (v k)⁻¹ * v k = 0 by simp [d])
    · simp only [map_sub, mapMulMulVecEq, mulVec_sub, mulVec_smul, symmApplyApplyApplySymmApplyEq, h, smul_zero, sub_zero]
  choose q hq using fun i => aIdentity_6 a2 (c := ((v k)⁻¹ • v) i) fun ρ => congrFun (sub_eq_zero.1 (a ρ)) i
  obtain ⟨e, x, e0, -, hx⟩ := den q
  rw [show idealEqFinrank q = (v k)⁻¹ • v from funext hq] at hx
  obtain rfl : x = 0 := inj (show Θ *ᵥ adjoinEqA x = Θ *ᵥ adjoinEqA 0 by
    rw [hx, mulVec_smul, mulVec_smul, show Θ *ᵥ v = 0 from h (.refl ℂ), show adjoinEqA 0 = (0 : MatrixMvPolynomialCondition n ℂ) from funext fun _ => Int.cast_zero]
    simp)
  simpa [adjoinEqA, d, e0] using (congrFun hx k).symm

theorem traceMemSpan {Q A B : FlipCondition n ℝ} (h : Q.PosDef) (e : Aᵀ * Q = -(Q * B)) (z : A ≠ 0) : (A * B).trace < 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := mulEqDiagonal_3 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have b : P' * B * P = -(P' * A * P)ᵀ := by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * e * P - t * P' * B * P - Pᵀ * Aᵀ * P'ᵀ * i'
  have m0 : P' * A * P ≠ 0 := fun e => z (by
    linear_combination (norm := noncomm_ring) P * e * P' - i * A * P * P' - A * i)
  rw [show A * B = A * P * (P' * B * P) * P' by linear_combination (norm := noncomm_ring) -(A * i * B * P * P') - A * B * i,
    trace_mul_comm, ← mul_assoc P', ← mul_assoc P', b, mul_neg, trace_neg, neg_lt_zero]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun e =>
    m0 (trace_mul_conjTranspose_self_eq_zero_iff.1 e)

variable {J : MatrixMvPolynomialCondition n ℝ} {J' : MatrixMvPolynomialCondition m ℝ} {ι : Type} (T : Finset ι)
theorem pull {R : ι → Matrix (Fin m) (Fin n) ℝ} (h : J' ∈ pts L') (hm : ∀ s x, R s * ad L ℝ x = ad L' ℝ (R s *ᵥ x) * R s)
    (hj : ∀ s, R s * ad L ℝ J = ad L' ℝ J' * R s) (inj : ∀ x, (∀ s ∈ T, R s *ᵥ x = 0) → x = 0)
    (cenImpl : ∀ x, ad L ℝ x = 0 → x = 0) : J ∈ pts L := by
  have e' : ∀ s (M : FlipCondition n ℝ), R s * (ad L ℝ J * M) = ad L' ℝ J' * (R s * M) := fun s M => by
    rw [← Matrix.mul_assoc, hj, Matrix.mul_assoc]
  have etaleLam : ∀ s, R s * matrixInProof_21 L J = matrixInProof_21 L' J' * R s := fun s => by
    rw [matrixInProof_21, matrixInProof_21, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, e', hj, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  have s0 := fun s => (matrixPosDef h).posSemidef.conjTranspose_mul_mul_same (R s)
  have q : (∑ s ∈ T, (R s)ᴴ * PureShimura.L.matrixInProof_17 L' J' * R s).PosDef := by
    refine .of_dotProduct_mulVec_pos (posSemidef_sum _ fun s _ => s0 s).1 fun v v0 => ?_
    obtain ⟨j, hj⟩ := not_forall.1 (mt (inj v) v0)
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s0 i).dotProduct_mulVec_nonneg v) ⟨j, (Classical.not_imp.1 hj).1, ?_⟩
    have := (matrixPosDef h).dotProduct_mulVec_pos (Classical.not_imp.1 hj).2
    rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
  refine ⟨ext_iff_mulVec.2 fun v => sub_eq_zero.1 (inj _ fun s _ => ?_), .of_dotProduct_mulVec_pos ?_ fun x x0 => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, pow_three, e', e', Matrix.mul_neg, hj, ← Matrix.neg_mul, ← h.1, pow_three,
      Matrix.mul_assoc, Matrix.mul_assoc, sub_self]
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_neg, transpose_mul, matrixCastEq, transpose_add, transpose_one, transpose_smul, sq, transpose_mul, add_mul,
      mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, mulIdentity_13, mul_neg, ← mul_assoc, mulIdentity_13, neg_mul, neg_neg, one_mul,
      mul_one, mul_assoc]
  · rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, traceIdentity, neg_pos]
    refine traceMemSpan q ?_ (mt (cenImpl x) x0)
    change _ = -(_ * ad L ℝ (matrixInProof_21 L J *ᵥ x))
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have t := matrixInProof_71 h.1 (matrixInProof_21 L' J' *ᵥ R s *ᵥ x)
    rw [sumIffAeval h] at t
    have u : (ad L' ℝ (R s *ᵥ x))ᵀ * PureShimura.L.matrixInProof_17 L' J' = -(PureShimura.L.matrixInProof_17 L' J' * ad L' ℝ (matrixInProof_21 L' J' *ᵥ R s *ᵥ x)) := by
      rw [PureShimura.L.matrixInProof_17, mul_neg, neg_mul, ← mul_assoc, mulIdentity_13, neg_mul, mul_assoc, mul_assoc, t]
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc _ (R s), hm, mulVec_mulVec, etaleLam, ← mulVec_mulVec,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hm, transpose_mul, Matrix.mul_assoc (R s)ᵀ, u, Matrix.mul_neg,
      Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
theorem jMemPts {Θ : ι → Matrix (Fin m) (Fin n) ℂ} (h : J' ∈ pts L') (re : ∀ s i j, star (Θ s i j) = Θ s i j)
    (hm : ∀ s x y, Θ s *ᵥ B L x y = B L' (Θ s *ᵥ x) (Θ s *ᵥ y)) (hj : ∀ s y, Θ s *ᵥ B L (comapIdentity J) y = B L' (comapIdentity J') (Θ s *ᵥ y))
    (inj : ∀ x, (∀ s ∈ T, Θ s *ᵥ x = 0) → x = 0) (cenImpl : ∀ x, (∀ y, B L x y = 0) → x = 0) : J ∈ pts L := by
  have e : ∀ s x, comapIdentity ((Θ s).map Complex.re *ᵥ x) = Θ s *ᵥ comapIdentity x := fun s x =>
    (comapIdentityEqOfReal _ x).trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => conj_eq_iff_re.1 (re s i j)))
  exact pull T (R := fun s => (Θ s).map Complex.re) h
    (fun s x => ext_iff_mulVec.2 fun v => injectiveComapIdentity (by simp only [← mulVec_mulVec, e, comapIdentityIdentity_3, hm]))
    (fun s => ext_iff_mulVec.2 fun v => injectiveComapIdentity (by simp only [← mulVec_mulVec, e, comapIdentityIdentity_3, hj]))
    (fun x a => injectiveComapIdentity (inj _ fun s b => (e s x).symm.trans (congrArg comapIdentity (a s b)))) fun x a => injectiveComapIdentity (cenImpl _ fun y => by
      rw [fderivIdentityEvalEq, comapIdentityEqOfRealHom, a, Matrix.map_zero _ ofReal_zero, zero_mulVec])

variable {W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (h : J ∈ pts L) (a : ∀ w ∈ W, S cjImpl w ∈ W) (b : ∀ w ∈ W, B L (comapIdentity J) w ∈ W)
include h a b
open scoped ComplexOrder in
theorem mulEqZero : ∀ w ∈ W, (∀ x ∈ W, w ⬝ᵥ isKillingDistinct L ℂ *ᵥ x = 0) → w = 0 := fun w m z => by_contra fun d => by
  have p := ((ofRealPosDef h.2).dotProduct_mulVec_pos (valueNeZero_22 (σ := cjImpl) d)).ne'
  have e : (-(isKillingDistinct L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).map ofReal = -(isKillingDistinct L ℂ * (1 + (2 : ℂ) • ad L ℂ (comapIdentity J) ^ 2)) := by
    rw [ofRealIdentity_10, comapIdentityEqOfRealHom, two_smul, two_smul]
    change ofRealHom.mapMatrix _ = _
    simp only [map_neg, map_mul, map_add, map_pow, map_one]; rfl
  rw [show star (S cjImpl w) = w from xIdentity_31 w, e, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, add_mulVec, one_mulVec, smul_mulVec, sq,
    ← mulVec_mulVec, ← fderivIdentityEvalEq, ← fderivIdentityEvalEq, z _ (add_mem (a w m) (W.smul_mem _ (b _ (b _ (a w m))))), neg_zero] at p
  exact p rfl
theorem mulEqSubring (s : Lie.Sub L W) {z : MatrixMvPolynomialCondition n ℂ} (c : ∀ w ∈ W, B L z w ∈ W) : ∃ u ∈ W, ∀ w ∈ W, B L (z - u) w = 0 := by
  obtain ⟨u, u1, primrecGtUnpair⟩ := subEqZero_6 W (mulEqZero h a b) z
  refine ⟨u, u1, fun w d => mulEqZero h a b _ (by rw [map_sub, LinearMap.sub_apply]; exact sub_mem (c w d) (s u u1 w d)) fun x e => ?_⟩
  rw [evalEqCoeff_2, neg_dotProduct, fderivIdentityEvalEq, vecMulTransposeDotProductMulVecEq, neg_neg]
  exact primrecGtUnpair _ (s w d x e)

end PureShimura.LT.A
