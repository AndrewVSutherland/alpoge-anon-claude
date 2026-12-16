import P.NumberFieldHouses.RestrictionOfScalars.NumberFieldBasisCondition2
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
import P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity
import P.Framework.SubmoduleSystems.MeasuredSystems.DirectedPartialSups

open scoped ENNReal
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module

section Regular
variable {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n] [DecidableEq ι]

private theorem matrixIdentity_207 (b : Basis n R S) (c : S) :
    funcGtCardIdentity b (c • (1 : Matrix ι ι S)) =
      Matrix.of fun k i => if k.1 = i.1 then Algebra.leftMulMatrix b c k.2 i.2 else 0 := by
  ext k i
  by_cases h : k.1 = i.1 <;> simp [funcGtCardIdentity, h, Matrix.one_apply]

private theorem matrixIdentity_651 [Fintype ι] (b : Basis n R S) (c c' : S) :
    funcGtCardIdentity b (c • (1 : Matrix ι ι S)) * funcGtCardIdentity b (c' • (1 : Matrix ι ι S)) =
      funcGtCardIdentity b ((c * c') • (1 : Matrix ι ι S)) := by
  rw [matrixIdentity_207, matrixIdentity_207, matrixIdentity_207, map_mul]
  ext k i
  by_cases h : k.1 = i.1 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_eq', h]

private theorem algebraMapEqMatrix [Fintype ι] (b : Basis n R S) (r : R) :
    funcGtCardIdentity b (algebraMap R S r • (1 : Matrix ι ι S)) = r • (1 : Matrix (ι × n) (ι × n) R) := by
  rw [matrixIdentity_207, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  ext k i
  by_cases h : k.1 = i.1 <;> by_cases h' : k.2 = i.2 <;> simp [Matrix.one_apply, h, h', Prod.ext_iff]

end Regular

section Cast
variable {𝔽 n ι κ : Type} [Field 𝔽] [NumberField 𝔽] [Fintype n]

private theorem reprIdentity_3 (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽) (k : n) :
    b.repr (y : 𝔽) k = (ω.repr y k : ℚ) := by
  have e : (y : 𝔽) = ∑ j, (ω.repr y j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem matrixIdentity_607 [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j)
    (t : Matrix κ ι (𝓞 𝔽)) : intMatrixCast ℚ (funcGtCardIdentity ω t) = funcGtCardIdentity b (mvPolynomialFractionRing t) := by
  ext k i
  simp only [intMatrixCast, funcGtCardIdentity, mvPolynomialFractionRing, Matrix.map_apply, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← map_mul, reprIdentity_3 ω b hb]

end Cast

private theorem matrixIdentity_269 {𝔽 ι : Type} [Field 𝔽] [DecidableEq ι] (c : 𝓞 𝔽) :
    mvPolynomialFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽))) = (c : 𝔽) • (1 : Matrix ι ι 𝔽) := by
  ext k i
  by_cases h : k = i <;> simp [mvPolynomialFractionRing, h]

private theorem matrixIdentity_165 {ι : Type} [DecidableEq ι] (q : ℤ) :
    intMatrixCast ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext k i
  by_cases h : k = i <;>
    simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, h, ↓reduceIte, smul_eq_mul,
      mul_one, mul_zero, Int.cast_zero]

section Index
variable {A : ArithmeticGaussianGeometry} {κ : Type} [Fintype κ] [DecidableEq κ] (ℓ : Nat.Primes)

private theorem grpOverIdentity_26 {q : ℤ} (hq : q ≠ 0) (S : A.M.Sub κ) :
    A.realize ℓ S = (A.pl ℓ).T.o.pow κ ⊓ (A.realize ℓ S).comap (q • (1 : Matrix κ κ ℤ)) := by
  have h := A.realize_inf_comap ℓ (q • (1 : Matrix κ κ ℤ)) ⊤ S
  rwa [matrixIdentity_165, SubmoduleSystem.Sub.comapSubmoduleIdentity_6 (Int.cast_ne_zero.2 hq).isUnit, SubmoduleSystem.Sub.comapIffValuation_4, top_inf_eq,
    ArithmeticProofFramework.ArithmeticGaussianGeometry.subIdentity_2] at h

private theorem relIdentity_83 {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1) (S : A.M.Sub κ)
    (ht : S.map (intMatrixCast ℚ t) = S) (hs : S.map (intMatrixCast ℚ s) = S) :
    A.localImageDefectENNReal ℓ t S = (A.pl ℓ).T.rel (A.realize ℓ S) (((A.pl ℓ).T.o.pow κ).map t) := by
  have algebraicClosureInProof_18 : (A.realize ℓ S).map t ≤ A.realize ℓ S := (A.map_realize_le ℓ t S).trans_eq (by rw [ht])
  have hXs : (A.realize ℓ S).map s ≤ A.realize ℓ S := (A.map_realize_le ℓ s S).trans_eq (by rw [hs])
  have hPrimrecSuccEqZero_3 : A.realize ℓ S ≤ (A.pl ℓ).T.o.pow κ := ((A.isPure_and_localRank_eq_rank ℓ S).1).2.1
  have rangeInProof_117 : (A.realize ℓ S).map t = A.realize ℓ S ⊓ ((A.pl ℓ).T.o.pow κ).map t := by
    refine le_antisymm (le_inf algebraicClosureInProof_18 (SubmoduleSystem.Sub.monoIdentity t hPrimrecSuccEqZero_3)) ?_
    have hc : (A.realize ℓ S).comap t ≤ (A.realize ℓ S).comap (q • (1 : Matrix κ κ ℤ)) := by
      rw [← hst, ← SubmoduleSystem.Sub.comapEqV]
      exact SubmoduleSystem.Sub.monotoneSetoid t (SubmoduleSystem.Sub.comapSubmoduleIff.1 hXs)
    have hinImpl : (A.pl ℓ).T.o.pow κ ⊓ (A.realize ℓ S).comap t ≤ A.realize ℓ S :=
      (inf_le_inf_left _ hc).trans (grpOverIdentity_26 ℓ hq S).ge
    rw [inf_comm, ← SubmoduleSystem.Sub.comapSubmoduleIdentity_2]
    exact SubmoduleSystem.Sub.monoIdentity t hinImpl
  rw [ArithmeticProofFramework.ArithmeticGaussianGeometry.localImageDefectENNReal, ht]
  refine RelAddEdistTheory.relIdentity_3 (A.pl ℓ).T.toMeasuredSubmoduleSystem ?_
  rw [inf_eq_right.2 algebraicClosureInProof_18, rangeInProof_117]

private theorem addEqENNReal {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1)
    (htsImpl : t * s = q • 1) (S : A.M.Sub κ) (ht : S.map (intMatrixCast ℚ t) = S) :
    A.localImageDefectENNReal ℓ s S + A.localImageDefectENNReal ℓ t S = ENNReal.ofReal (padicValInt ℓ q * FiniteMassSubmoduleSystem.rank S) := by
  have hkerImpl : SubmoduleSystem.Sub.comap (intMatrixCast ℚ s) (⊥ : A.M.Sub κ) = ⊥ := by
    refine le_antisymm ?_ bot_le
    calc SubmoduleSystem.Sub.comap (intMatrixCast ℚ s) ⊥ ≤ SubmoduleSystem.Sub.comap (intMatrixCast ℚ s) (SubmoduleSystem.Sub.comap (intMatrixCast ℚ t) ⊥) :=
          SubmoduleSystem.Sub.monotoneSetoid _ bot_le
      _ = SubmoduleSystem.Sub.comap (intMatrixCast ℚ (t * s)) ⊥ := by
          rw [SubmoduleSystem.Sub.comapEqV]
          congr 1
          ext i j
          simp [intMatrixCast, Matrix.mul_apply]
      _ = ⊥ := by
        rw [htsImpl, matrixIdentity_165, SubmoduleSystem.Sub.comapSubmoduleIdentity_6 (Int.cast_ne_zero.2 hq).isUnit, SubmoduleSystem.Sub.comapIffValuation_4]
  have h := ArithmeticProofFramework.ArithmeticGaussianGeometry.relEqEvalDistinct ℓ s t S
  have himgImpl : ArithmeticProofFramework.ArithmeticGaussianGeometry.rationalImage t S = S := ht
  have honeImpl : A.localImageDefectENNReal ℓ (1 : Matrix κ κ ℤ) S = 0 := ArithmeticProofFramework.ArithmeticGaussianGeometry.localImageDefectENNReal_eq_zero_of_leftInverse ℓ (Matrix.mul_one 1) S
  have himg1 : ArithmeticProofFramework.ArithmeticGaussianGeometry.rationalImage (1 : Matrix κ κ ℤ) S = S := by
    show S.map (intMatrixCast ℚ 1) = S
    rw [intMatrixCast, Matrix.map_one _ Int.cast_zero Int.cast_one, SubmoduleSystem.Sub.matrixEqS]
  have hk : ArithmeticProofFramework.ArithmeticGaussianGeometry.restrictedKernel s S = ⊥ := by
    show S ⊓ _ = ⊥
    rw [hkerImpl, inf_bot_eq]
  rw [himgImpl, hk, ArithmeticProofFramework.ArithmeticGaussianGeometry.subEqBot, (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, hst,
    ArithmeticProofFramework.ArithmeticGaussianGeometry.localImageDefectENNReal_zsmul ℓ hq, honeImpl, zero_add, himg1] at h
  exact h.symm

end Index

section Lipschitz
variable {L : Type} [Lattice L] [RealValuedLattice L]

private theorem subLeMul_7 {F G : L → ℝ} {c : ℝ} (hF : Monotone F) (hG : Monotone G)
    (hsum : ∀ x, F x + G x = c * val x) (x y : L) : |F x - F y| ≤ c * RealValuedLattice.rankDistance x y := by
  have key : ∀ u w : L, u ≤ w → F w - F u ≤ c * (val w - val u) := fun u w h => by
    have := hG h
    have hu := hsum u
    have hw := hsum w
    linarith
  have h₁ : F x - F y ≤ c * RealValuedLattice.rankDistance x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_left : x ≤ x ⊔ y)
    have := hF (inf_le_right : x ⊓ y ≤ y)
    rw [RealValuedLattice.rankDistance]
    linarith
  have h₂ : F y - F x ≤ c * RealValuedLattice.rankDistance x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_right : y ≤ x ⊔ y)
    have := hF (inf_le_left : x ⊓ y ≤ x)
    rw [RealValuedLattice.rankDistance]
    linarith
  exact abs_sub_le_iff.2 ⟨h₁, h₂⟩

private theorem leAntisymmLeOfForallPosLeAddEq {F : L → ℝ} {c v : ℝ} (hc : 0 ≤ c) (hvImpl : 0 ≤ v)
    (hlip : ∀ x y, |F x - F y| ≤ c * RealValuedLattice.rankDistance x y) (P : L → Prop) (hP : ∀ y, P y → F y = v * val y)
    (hd : ∀ x, ∀ ε > 0, ∃ y, P y ∧ RealValuedLattice.rankDistance x y < ε) (x : L) : F x = v * val x := by
  have key : ∀ ε : ℝ, 0 < ε → |F x - v * val x| ≤ 0 + ε := fun ε hε => by
    have hK : 0 < c + v + 1 := by linarith
    obtain ⟨y, hy, hxy⟩ := hd x (ε / (c + v + 1)) (div_pos hε hK)
    have h₁ := hlip x y
    have h₂ : |val y - val x| ≤ RealValuedLattice.rankDistance x y := (RealValuedLattice.subBound y x).trans_eq (RealValuedLattice.supCommInfCommEq y x)
    have h₃ : |F x - v * val x| ≤ |F x - F y| + v * |val y - val x| := by
      have e : F x - v * val x = (F x - F y) + v * (val y - val x) := by rw [hP y hy]; ring
      rw [e]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hvImpl])
    have h₄ : (c + v + 1) * (ε / (c + v + 1)) = ε := mul_div_cancel₀ _ hK.ne'
    have h₅ := RealValuedLattice.valueNonneg_8 x y
    nlinarith [mul_le_mul_of_nonneg_left h₂ hvImpl]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add key))

end Lipschitz

theorem normNatAbs : ArithmeticAllDegreesFormCondition_43 := by
  intro uniformMordellCountSharpEqRoot hw A 𝔽 _ _ ω E ℓ ι _ _ S a _ ha
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ) with circleMapInProof_6
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [circleMapInProof_6] using hN
  have hdvd : a ∣ (q : 𝓞 𝔽) := by
    have h := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at h
    simpa [circleMapInProof_6] using h
  obtain ⟨a', ha'⟩ := hdvd
  have hSubtypeDistinct : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ha'
    exact hq (Int.cast_eq_zero.1 ha')
  have hvImpl : padicValInt ℓ q = padicValInt ℓ (Algebra.norm ℤ a) := by simp [circleMapInProof_6, padicValInt, Int.natAbs_abs]
  set t := funcGtCardIdentity ω (a • (1 : Matrix ι ι (𝓞 𝔽))) with adicAbvAddLeMax_2
  set s := funcGtCardIdentity ω (a' • (1 : Matrix ι ι (𝓞 𝔽))) with hs_defImpl
  have hqc : (q : 𝓞 𝔽) = algebraMap ℤ (𝓞 𝔽) q := (eq_intCast _ q).symm
  have hst : s * t = q • 1 := by
    rw [hs_defImpl, adicAbvAddLeMax_2, matrixIdentity_651, mul_comm, ← ha', hqc, algebraMapEqMatrix]
  have htsImpl : t * s = q • 1 := by
    rw [hs_defImpl, adicAbvAddLeMax_2, matrixIdentity_651, ← ha', hqc, algebraMapEqMatrix]
  have edgeInProof_6 : ∀ c : 𝓞 𝔽, c ≠ 0 → ∀ S : E.B.M.Sub ι,
      (E.st.e ι S).map (intMatrixCast ℚ (funcGtCardIdentity ω (c • (1 : Matrix ι ι (𝓞 𝔽))))) = E.st.e ι S := by
    intro c hc S
    have hc' : (c : 𝔽) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hc
    rw [matrixIdentity_607 ω E.b E.b_eq, matrixIdentity_269, ← E.st.map, SubmoduleSystem.Sub.smulMemMapSmulEq hc'.isUnit,
      SubmoduleSystem.Sub.matrixEqS]
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) = finrank ℚ 𝔽 := by simp
  have hsum : ∀ S : E.B.M.Sub ι, A.localImageDefectENNReal ℓ s (E.st.e ι S) + A.localImageDefectENNReal ℓ t (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * finrank ℚ 𝔽 * FiniteMassSubmoduleSystem.rank S) := by
    intro S
    rw [addEqENNReal ℓ hq hst htsImpl _ (edgeInProof_6 a ha S), E.st.logLeNatAbs, hd, mul_assoc]
  have hSubInProof_3 : ∀ S : E.B.M.Sub ι, A.localImageDefectENNReal ℓ t (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, add_top] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hSubInProof_2 : ∀ S : E.B.M.Sub ι, A.localImageDefectENNReal ℓ s (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, top_add] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hmono : ∀ {u : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}
      {w : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}, w * u = q • 1 →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (intMatrixCast ℚ u) = E.st.e ι S) →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (intMatrixCast ℚ w) = E.st.e ι S) →
      Monotone fun S : E.B.M.Sub ι => A.localImageDefectENNReal ℓ u (E.st.e ι S) := by
    intro u w hwu hu hw' S S' h
    simp only
    rw [relIdentity_83 ℓ hq hwu _ (hu S) (hw' S), relIdentity_83 ℓ hq hwu _ (hu S') (hw' S')]
    exact RelAddEdistTheory.relBound_3 _ ((A.realize ℓ).monotone (OrderHomClass.mono (E.st.e ι) h)) _
  have hHmonoIdentity_6 := hmono hst (edgeInProof_6 a ha) (edgeInProof_6 a' hSubtypeDistinct)
  have hHmonoIdentity_10 := hmono htsImpl (edgeInProof_6 a' hSubtypeDistinct) (edgeInProof_6 a ha)
  set F : E.B.M.Sub ι → ℝ := fun S => (A.localImageDefectENNReal ℓ t (E.st.e ι S)).toReal with hF
  set G : E.B.M.Sub ι → ℝ := fun S => (A.localImageDefectENNReal ℓ s (E.st.e ι S)).toReal with hG
  have monicInProof_34 : Monotone F := fun S S' h => ENNReal.toReal_mono (hSubInProof_3 S') (hHmonoIdentity_6 h)
  have monicInProof_33 : Monotone G := fun S S' h => ENNReal.toReal_mono (hSubInProof_2 S') (hHmonoIdentity_10 h)
  have hc : 0 ≤ (padicValInt ℓ q : ℝ) * finrank ℚ 𝔽 := by positivity
  have hFG : ∀ S, F S + G S = (padicValInt ℓ q * finrank ℚ 𝔽) * val S := by
    intro S
    have h := congrArg ENNReal.toReal (hsum S)
    rw [ENNReal.toReal_add (hSubInProof_2 S) (hSubInProof_3 S), ENNReal.toReal_ofReal (mul_nonneg hc (FiniteMassSubmoduleSystem.valueNonneg_5 S))] at h
    rw [FiniteMassSubmoduleSystem.subCardEq, ← h, hF, hG]
    ring
  have hlip := subLeMul_7 monicInProof_34 monicInProof_33 hFG
  have injectiveWord : ∀ S', E.B.IsStepGenerated S' → F S' = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * val S' := by
    intro S' hS'
    rw [hF]
    simp only
    rw [hw A 𝔽 ω E ℓ ι S' a hS' ha, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 S')),
      FiniteMassSubmoduleSystem.subCardEq]
  have key := leAntisymmLeOfForallPosLeAddEq hc (Nat.cast_nonneg _) hlip _ injectiveWord (fun S ε hε => (uniformMordellCountSharpEqRoot A 𝔽 ω E).2.2 ι S ε hε) S
  rw [← ENNReal.ofReal_toReal (hSubInProof_3 S)]
  change ENNReal.ofReal (F S) = _
  rw [key, FiniteMassSubmoduleSystem.subCardEq]

end Arithmetic.AllDegreesForm
