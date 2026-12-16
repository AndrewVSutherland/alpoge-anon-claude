module
public import P.EffectiveFunctionFields.DivisorialForms.Subfield
import P.EffectiveFunctionFields.DivisorialForms.AlgebraicIndependent

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Fintype
open scoped Nat

variable {g M : ℕ}

private theorem subalgebraEqZero_7 (o : Option (Fin g)) (G : subalgebraOpens g) :
    MatrixConditionSubmonoidSingleData.subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) (Pi.single (.inr o) 1) (subalgebraOpens_12 g G) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine MatrixConditionSubmonoidSingleData.subalgebraInProof_12.subalgebraEqD _ _
    (F := fun y => MatrixConditionSubmonoidSingleData.subalgebraInProof_12.castSuccEqLast G fun s => y (.inl s))
    (fun y => (MatrixConditionSubmonoidSingleData.subalgebraInProof_12.subalgebraIdentity G ⟨fun s => y.1 (.inl s), y.2⟩).symm) x ?_
  have h : (fun t : ℂ => MatrixConditionSubmonoidSingleData.subalgebraInProof_12.castSuccEqLast G fun s =>
      (x.1 + t • (Pi.single (.inr o) 1 : arithmeticAbelianHeights_35 g → ℂ)) (.inl s)) =
      fun _ => MatrixConditionSubmonoidSingleData.subalgebraInProof_12.castSuccEqLast G fun s => x.1 (.inl s) := by
    funext t
    congr 1
    funext s
    simp
  rw [h]
  exact hasDerivAt_const _ _

private theorem subalgebraEqSubalgebraOpens_2 (c : CharZeroDerivationRankGermData g M) :
    MatrixConditionSubmonoidSingleData.subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) (Pi.single (.inr none) 1) (subalgebraOpens_2 M c) =
      subalgebraOpens_20 0 M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  refine MatrixConditionSubmonoidSingleData.subalgebraInProof_12.subalgebraEqD _ _
    (F := fun y => y (.inr none) *
      prodCexp 0 M (matrixInProof_68 fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c)
    (fun _ => rfl) x ?_
  have h : (fun t : ℂ => (x.1 + t • (Pi.single (.inr none) 1 : arithmeticAbelianHeights_35 g → ℂ)) (.inr none) *
      prodCexp 0 M (matrixInProof_68 fun s => (x.1 + t • (Pi.single (.inr none) 1 : arithmeticAbelianHeights_35 g → ℂ)) (.inl s))
        ((1 : ℂ) • fun i => (x.1 + t • (Pi.single (.inr none) 1 : arithmeticAbelianHeights_35 g → ℂ)) (.inr (some i))) c) =
      fun t => (x.1 (.inr none) + t) * (subalgebraOpens_20 0 M 1 c).1 x := by
    funext t
    simp
    exact Or.inl (by show _ = prodCexp 0 M _ ((1 : ℂ) • _) c; rw [one_smul])
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℂ)).const_add (x.1 (.inr none))).mul_const ((subalgebraOpens_20 0 M 1 c).1 x)

private theorem subalgebraEqSubalgebraOpens_3 (j : Fin g) (c : CharZeroDerivationRankGermData g M) :
    MatrixConditionSubmonoidSingleData.subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) (Pi.single (.inr (some j)) 1) (subalgebraOpens_2 M c) =
      (2 * Real.pi * Complex.I : ℂ) • (subalgebraOpens_21 g * subalgebraOpens_20 {j} M 1 c) := by
  have h : derivationSubalgebraOpens j (subalgebraOpens_2 M c) = subalgebraOpens_21 g * subalgebraOpens_20 {j} M 1 c := by
    rw [subalgebraOpens_2, Derivation.leibniz, subalgebraOpensIdentity, subalgebraOpensEqZero, smul_zero,
      add_zero, smul_eq_mul, Multiset.cons_zero]
  rw [← h, derivationSubalgebraOpens, Derivation.smul_apply, smul_smul, mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_smul]

private theorem subalgebraOpensIdentity_13 : subalgebraOpens_23 g (subalgebraOpens_21 g) = subalgebraOpens_8 g :=
  Subtype.ext (funext fun _ => rfl)

private theorem subalgebraOpensIdentity_15 (s : Multiset (Fin g)) (c : CharZeroDerivationRankGermData g M) :
    subalgebraOpens_23 g (subalgebraOpens_20 s M 1 c) = subalgebraOpens_9 s M c := by
  refine Subtype.ext (funext fun x => ?_)
  show prodCexp s M (matrixInProof_68 fun t => x.1 t) ((1 : ℂ) • fun _ => (0 : ℂ)) c = prodCexp s M (matrixInProof_68 x.1) 0 c
  rw [one_smul]
  rfl

private def arithmeticAbelianHeights_5 (hM : 0 < M) : CharZeroDerivationRankGermData g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)

private theorem subalgebraOpens_50 (hM : 0 < M) (s : Multiset (Fin g)) (x : opensInProof g) :
    (subalgebraOpens_9 s M (arithmeticAbelianHeights_5 (g := g) hM)).1 x = prodCexp_2 s (matrixInProof_68 x.1) 0 0 := by
  show prodCexp_2 s _ (fun j => (((⟨0, hM⟩ : Fin M) : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + (((⟨0, hM⟩ : Fin M) : ℕ) : ℂ) / M) = _
  congr 1 <;> funext j <;> simp

private theorem subalgebraOpens_45 (hM : 0 < M) (j : Fin g) :
    subalgebraOpens_9 {j} M (arithmeticAbelianHeights_5 (g := g) hM) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  rw [subalgebraOpens_50]
  have h := prodCexpEqCard {j} (matrixInProof_68 x.1) 0 0
  rw [neg_zero, neg_zero, Multiset.card_singleton, pow_one, neg_one_mul] at h
  show _ = (0 : ℂ)
  linear_combination h / 2

private theorem siegelMatrix_2 : SiegelImpl (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul Complex.I, ?_⟩
  have h : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h]
  exact Matrix.PosDef.one

private theorem cexpEqExp_11 (u : Fin g → ℝ) :
    cexpInProof (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 u =
      ((Real.exp (-Real.pi * ∑ j, u j ^ 2) : ℝ) : ℂ) := by
  rw [cexpInProof, Complex.ofReal_exp]
  congr 1
  have hvImpl : Matrix.mulVec (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) (fun j => (u j : ℂ)) = fun j => Complex.I * u j := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [hvImpl]
  simp only [dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination (Real.pi * (u j : ℂ) ^ 2) * Complex.I_sq

private theorem prodCexpNeZero_2 :
    prodCexp_2 0 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 ≠ 0 := by
  set r : (Fin g → ℤ) → ℝ := fun n => Real.exp (-Real.pi * ∑ j, ((n j : ℝ) + (0 : Fin g → ℝ) j) ^ 2) with hr
  have htermImpl : ∀ n : Fin g → ℤ, prodInProof 0 (fun j => (n j : ℝ) + (0 : Fin g → ℝ) j) *
      cexpInProof (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 (fun j => (n j : ℝ) + (0 : Fin g → ℝ) j) =
      ((r n : ℝ) : ℂ) := fun n => by
    rw [cexpEqExp_11]
    simp [prodInProof, hr]
  have hs : Summable r := (prodGt_4 0 siegelMatrix_2 0 0).congr fun n => by
    rw [htermImpl, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpos : 0 < ∑' n, r n := hs.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  rw [prodCexp_2]
  simp_rw [htermImpl]
  rw [← Complex.ofReal_tsum]
  exact_mod_cast hpos.ne'

private theorem subalgebraOpens_42 (hM : 0 < M) :
    subalgebraOpens_9 0 M (arithmeticAbelianHeights_5 (g := g) hM) ≠ 0 := by
  obtain ⟨x, hx, -⟩ := matrixIdentity_48 (siegelMatrix_2 (g := g)) 1
  intro h0
  have h := congrArg (fun F : subalgebraOpens g => F.1 x) h0
  rw [subalgebraOpens_50, hx] at h
  exact prodCexpNeZero_2 h

private theorem detEqSubmatrix_6 {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix (Option n) (Option n) R) (h : ∀ j, A none (some j) = 0) :
    A.det = A none none * (A.submatrix some some).det := by
  rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0, 0} n) A]
  have hA : Matrix.reindex (Equiv.optionEquivSumPUnit.{0, 0} n) (Equiv.optionEquivSumPUnit.{0, 0} n) A =
      Matrix.fromBlocks (A.submatrix some some) (Matrix.of fun i (_ : PUnit.{1}) => A (some i) none) 0
        (Matrix.of fun (_ _ : PUnit.{1}) => A none none) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr, h]
  rw [hA, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique (Matrix.of fun (_ _ : PUnit.{1}) => A none none)]
  simp only [Matrix.of_apply]
  ring

private def elimInProof_125 (hM : 0 < M) (E : Fin g → CharZeroDerivationRankGermData g M) (o : Option (Fin g)) :
    CharZeroDerivationRankGermData g M :=
  o.elim (arithmeticAbelianHeights_5 hM) E

private def subalgebraOpens_55 (hM : 0 < M) (f : Frame g M) (E : Fin g → CharZeroDerivationRankGermData g M) :
    arithmeticAbelianHeights_35 g → subalgebraOpens_11 g :=
  Sum.elim (fun s => subalgebraOpens_12 g (expInProof_5 M (f s))) fun o => subalgebraOpens_2 M (elimInProof_125 hM E o)

private theorem subalgebraNeZero_4 (hM : 0 < M) {f : Frame g M} (hf : subalgebraOpens_3 M f ≠ 0)
    {E : Fin g → CharZeroDerivationRankGermData g M} (hE : subalgebraOpens_4 M E ≠ 0) :
    MatrixConditionSubmonoidSingleData.subalgebraInProof_12.matrixDependent (subalgebraOpens_55 hM f E) ≠ 0 := by
  classical
  set J := Matrix.of fun s t : arithmeticAbelianHeights_35 g =>
    MatrixConditionSubmonoidSingleData.subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) (Pi.single t 1) (subalgebraOpens_55 hM f E s) with hJImpl
  have h12 : J.toBlocks₁₂ = 0 := by
    ext s o
    simp [J, Matrix.toBlocks₁₂, subalgebraOpens_55, subalgebraEqZero_7]
  have h11Impl : J.toBlocks₁₁ = (subalgebraOpens_12 g).mapMatrix (Matrix.of fun s t : arithmeticAbelianHeights_4 g =>
      MatrixConditionSubmonoidSingleData.subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (expInProof_5 M (f s))) := by
    exact Matrix.ext fun s t => subalgebraOpensIdentity_2 t _
  have hdetImpl : MatrixConditionSubmonoidSingleData.subalgebraInProof_12.matrixDependent (subalgebraOpens_55 hM f E) =
      subalgebraOpens_12 g (MatrixConditionSubmonoidSingleData.subalgebraInProof_12.matrixDependent fun s => expInProof_5 M (f s)) * J.toBlocks₂₂.det := by
    show J.det = _
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks J]
    rw [h12, Matrix.det_fromBlocks_zero₁₂, h11Impl, ← AlgHom.map_det]
    rfl
  have hbase : MatrixConditionSubmonoidSingleData.subalgebraInProof_12.matrixDependent (fun s => expInProof_5 M (f s)) ≠ 0 := fun h1 => hf (by
    simp [subalgebraOpens_3, subalgebraOpens_5, h1])
  obtain ⟨hκ, hG⟩ : subalgebraOpens_8 g ^ (g + 2) ≠ 0 ∧
      (Matrix.of fun i j => subalgebraOpens_9 {j} M (E i)).det ≠ 0 := by
    rw [subalgebraOpens_4] at hE
    exact ⟨left_ne_zero_of_mul hE, right_ne_zero_of_mul hE⟩
  have hN : (subalgebraOpens_23 g).mapMatrix J.toBlocks₂₂ = Matrix.of fun o o' : Option (Fin g) =>
      o'.elim (subalgebraOpens_9 0 M (elimInProof_125 hM E o)) fun j =>
        (2 * Real.pi * Complex.I : ℂ) • (subalgebraOpens_8 g * subalgebraOpens_9 {j} M (elimInProof_125 hM E o)) := by
    ext o o'
    rcases o' with _ | j
    · simp [J, Matrix.toBlocks₂₂, subalgebraOpens_55, subalgebraEqSubalgebraOpens_2, subalgebraOpensIdentity_15]
    · simp [J, Matrix.toBlocks₂₂, subalgebraOpens_55, subalgebraEqSubalgebraOpens_3, subalgebraOpensIdentity_15,
        subalgebraOpensIdentity_13]
  have hCardEqBy_34 : subalgebraOpens_23 g J.toBlocks₂₂.det ≠ 0 := by
    rw [AlgHom.map_det, hN, detEqSubmatrix_6 _ fun j => by
      simp [elimInProof_125, subalgebraOpens_45]]
    have hsub : (Matrix.of fun o o' : Option (Fin g) =>
        o'.elim (subalgebraOpens_9 0 M (elimInProof_125 hM E o)) fun j =>
          (2 * Real.pi * Complex.I : ℂ) • (subalgebraOpens_8 g * subalgebraOpens_9 {j} M (elimInProof_125 hM E o))).submatrix
          some some = (algebraMap ℂ (subalgebraOpens g) (2 * Real.pi * Complex.I) * subalgebraOpens_8 g) •
        Matrix.of fun i j => subalgebraOpens_9 {j} M (E i) := by
      ext i j
      simp [elimInProof_125, Algebra.smul_def, mul_assoc]
    rw [hsub, Matrix.det_smul]
    refine mul_ne_zero (subalgebraOpens_42 hM) (mul_ne_zero (pow_ne_zero _ ?_) hG)
    refine mul_ne_zero ?_ (fun h => hκ (by rw [h, zero_pow (by omega)]))
    exact (map_ne_zero_iff _ (algebraMap ℂ (subalgebraOpens g)).injective).2 Complex.two_pi_I_ne_zero
  rw [hdetImpl]
  refine mul_ne_zero ((map_ne_zero_iff _ injectiveSubalgebraOpens_2).2 hbase) fun h => hCardEqBy_34 ?_
  rw [h, map_zero]

private theorem isPreconnectedOpens : IsPreconnected (opensInProof_3 g : Set (arithmeticAbelianHeights_35 g → ℂ)) :=
  (show Convex ℝ (opensInProof_3 g : Set (arithmeticAbelianHeights_35 g → ℂ)) from
    fun _ hx _ hy _ _ ha hb hab => convexMatrix hx hy ha hb hab).isPreconnected

theorem algebraicIndependentGt_6 (hM : 0 < M) {f : Frame g M} (hf : subalgebraOpens_3 M f ≠ 0)
    {E : Fin g → CharZeroDerivationRankGermData g M} (hE : subalgebraOpens_4 M E ≠ 0) : ∃ c : Fin (g + 1) → CharZeroDerivationRankGermData g M,
    AlgebraicIndependent ℚ
      (Sum.elim (fun i => fractionRingSubalgebraOpens g (algebraMapExp M (f i))) fun j => algebraMapSubalgebraOpens M (c j)) := by
  classical
  refine ⟨fun k => elimInProof_125 hM E (finSuccEquiv g k), ?_⟩
  have hC : AlgebraicIndependent ℂ (subalgebraOpens_55 hM f E) :=
    MatrixConditionSubmonoidSingleData.subalgebraInProof_12.algebraicIndependent_7 isPreconnectedOpens
      (subalgebraNeZero_4 hM hf hE)
  have hF := (hC.map' (f := IsScalarTower.toAlgHom ℂ (subalgebraOpens_11 g) (SubalgebraOpensCarrier g))
    (IsFractionRing.injective _ _)).restrictScalars (R := ℚ) (algebraMap ℚ ℂ).injective
  have hc := hF.comp (Sum.map id (finSuccEquiv g))
    (Sum.map_injective.2 ⟨Function.injective_id, (finSuccEquiv g).injective⟩)
  convert hc using 1
  funext i
  rcases i with i | k
  · exact IsFractionRing.lift_algebraMap (g := (subalgebraOpens_7 g).toRingHom) injectiveSubalgebraOpens _
  · rfl

end Arithmetic.AbelianHeights.SizedThetaPresentations
