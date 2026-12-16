import P.NumberFieldAbc.NumberFieldGaussianGeometry.NumberFieldBasisFinrankActData

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]

theorem matrixOfApplyEq_2 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t : Matrix κ ι ℤ) :
    funcGtCardIdentity b (intMatrixCast S t) = intMatrixCast R (matrixInProof_109 n t) := by
  ext k i
  simp only [funcGtCardIdentity, matrixInProof_109, intMatrixCast, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp

theorem mulIdentity_348 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ]
    (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : funcGtCardIdentity b (t * s) = funcGtCardIdentity b t * funcGtCardIdentity b s := by
  ext k i
  simp only [funcGtCardIdentity, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem addIdentity_293 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t t' : Matrix κ ι S) :
    funcGtCardIdentity b (t + t') = funcGtCardIdentity b t + funcGtCardIdentity b t' := by
  ext k i
  simp [funcGtCardIdentity]

omit [Fintype n] in
theorem selInProof (f : κ → ι) : matrixInProof_109 n (selImpl ℤ f) = selImpl ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixInProof_109, selImpl, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]

omit [Fintype n] in
theorem matrixIdentity_357 [DecidableEq ι] (q : ℤ) : matrixInProof_109 n (q • (1 : Matrix ι ι ℤ)) =
    q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixInProof_109, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']

private theorem reprIdentity_25 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) :
    b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem matrixOfApplyEq {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) :
    funcGtCardIdentity b (mvPolynomialFractionRing t) = intMatrixCast ℚ (funcGtCardIdentity ω t) := by
  ext k i
  simp only [funcGtCardIdentity, mvPolynomialFractionRing, intMatrixCast, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← reprIdentity_25 b_eq]
  rfl

end Arithmetic.AllDegreesForm

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

section mapInf
variable {n ι κ : Type} [Fintype n] [DecidableEq n]

private theorem selInProof_5 {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    funcGtCardIdentity b (selImpl 𝔽 f) = selImpl ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [funcGtCardIdentity, selImpl, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]

end mapInf

namespace ClosedSubMatrixActData
variable {T T' : ClosedSubmoduleSystem} {n : Type} [Fintype n] [DecidableEq n] (h : ClosedSubMatrixActData T T' n) {ι κ : Type}
  [Fintype ι] [Fintype κ]

theorem iffUnfoldClosed (S : T'.Sub ι) : T'.IsPure S ↔ T.IsPure (h.e ι S) := by
  unfold ClosedSubmoduleSystem.IsPure
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.finrankEqSubmodule, ← h.finrankEqSubmodule, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]

theorem cardIdentity_69 (S : T'.Sub ι) : T.localRank (h.e ι S) = Fintype.card n * T'.localRank S := by
  unfold ClosedSubmoduleSystem.localRank
  rw [← h.o ι, ← h.finrankEqSubmodule, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]

include h in
theorem subgroupEquivProd {ℓ : ℕ} (hT : T.SubmoduleSystemSubCondition ℓ) : T'.SubmoduleSystemSubCondition ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, matrixIdentity_357, h.finrankEqSubmodule]
  exact hT _ ((h.mem S).1 hS) q hq

theorem directSumSubmodulesEqEquiv (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.directSum S') = (h.e ι S).comap (selImpl ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').comap (selImpl ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [SubmoduleSystem.Sub.directSumSubmodulesEqComap, (h.e _).map_inf, h.comap, h.comap, selInProof, selInProof]

theorem submoduleSystemSubEq_3 : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [SubmoduleSystem.Sub.nIdentity] using h.o Unit

end ClosedSubMatrixActData

namespace BasisBoundedLatticeHomSubActData
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : FiniteMassSubmoduleSystem.{0} ℚ}
  {N : FiniteMassSubmoduleSystem.{0} 𝔽} (st : BasisBoundedLatticeHomSubActData b M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem directSumSubmodulesEqEquiv (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.directSum S') = (st.e ι S).comap (selImpl ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').comap (selImpl ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [SubmoduleSystem.Sub.directSumSubmodulesEqComap, map_inf, st.comap, st.comap, selInProof_5, selInProof_5]

theorem evalDistinctIdentity_9 (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (intMatrixCast 𝔽 t)) = (st.e ι S).map (intMatrixCast ℚ (matrixInProof_109 n t)) := by
  rw [st.map, matrixOfApplyEq_2]

theorem comapSubmoduleIdentity_49 (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.comap (intMatrixCast 𝔽 t)) = (st.e κ S).comap (intMatrixCast ℚ (matrixInProof_109 n t)) := by
  rw [st.comap, matrixOfApplyEq_2]

end BasisBoundedLatticeHomSubActData

theorem matrixEqS_2 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type} [Fintype ι]
    [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [SubmoduleSystem.Sub.arithmeticActionIdentity_14, arithmeticActionIdentity_22, arithmeticActionEqLinearMap, Submodule.map_smul _ _ _ ha, Submodule.map_id]

end Arithmetic.AllDegreesForm

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

variable {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω) (ℓ : Nat.Primes) {T' : ClosedSubmoduleSystem}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

def NumberFieldBasisFinrankActData.subInProof_84 (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.realize ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.realize ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))

namespace NumberFieldBasisFinrankActData

@[simp] theorem grpOverIdentity_10 (S : E.B.M.Sub ι) : h.e ι (E.subInProof_84 ℓ h ι S) = A.realize ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _

theorem keyCardEq (S : E.B.M.Sub ι) : T'.IsPure (E.subInProof_84 ℓ h ι S) ∧ T'.localRank (E.subInProof_84 ℓ h ι S) =
    FiniteMassSubmoduleSystem.rank S := by
  refine ⟨(h.iffUnfoldClosed _).2 (by rw [grpOverIdentity_10]; exact (A.isPure_and_localRank_eq_rank ℓ _).1), ?_⟩
  have key := h.cardIdentity_69 (E.subInProof_84 ℓ h ι S)
  rw [grpOverIdentity_10, (A.isPure_and_localRank_eq_rank ℓ _).2, E.st.logLeNatAbs] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem directSumSubmodulesIdentity_10 (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.subInProof_84 ℓ h (ι ⊕ κ) (S.directSum S') = (E.subInProof_84 ℓ h ι S).directSum (E.subInProof_84 ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.directSumSubmodulesEqEquiv, grpOverIdentity_10, grpOverIdentity_10, grpOverIdentity_10, E.st.directSumSubmodulesEqEquiv, ← top_inf_eq ((E.st.e ι S).comap _),
    ← InfAssocFromRowsTheory.selIdentity_2 (R := ℚ), ← InfAssocFromRowsTheory.selIdentity_2 (R := ℚ), A.realize_inf_comap, A.realize_inf_comap,
    show A.realize ℓ ⊤ = _ from (A.grpOverPrimes_2 ℓ).subIdentity_2 A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro x hx
  have h1 := (SubmoduleSystem.Sub.comapSubmoduleIff_2.1 hx.1)
  have h2 := (SubmoduleSystem.Sub.comapSubmoduleIff_2.1 hx.2)
  rw [SubmoduleSystem.Sub.aevalMemSubmodule_3]
  rintro ⟨j | j, m⟩
  · exact SubmoduleSystem.Sub.aevalMemSubmodule_3.1 ((A.isPure_and_localRank_eq_rank ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact SubmoduleSystem.Sub.aevalMemSubmodule_3.1 ((A.isPure_and_localRank_eq_rank ℓ (E.st.e κ S')).1.2.1 h2) (j, m)

theorem comapSubmoduleIdentity_26 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.subInProof_84 ℓ h ι (S ⊓ S'.comap (intMatrixCast 𝔽 t)) =
        E.subInProof_84 ℓ h ι S ⊓ (E.subInProof_84 ℓ h κ S').comap t := by
  apply (h.e ι).injective
  rw [grpOverIdentity_10, map_inf, E.st.comapSubmoduleIdentity_49, A.realize_inf_comap, map_inf, h.comap, grpOverIdentity_10, grpOverIdentity_10]

theorem appEqAct (a : T'.Action (renamingGroup MixedAlphabetIndex))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.localAct ℓ).app g (h.e ι S))
    (g : renamingGroup MixedAlphabetIndex) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.subInProof_84 ℓ h ι S) =
        E.subInProof_84 ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, grpOverIdentity_10, grpOverIdentity_10, A.localAct_realize, E.act]

theorem finrankIdentity_15 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.subInProof_84 ℓ h κ (S.map (intMatrixCast 𝔽 t)))
        ((E.subInProof_84 ℓ h ι S).map t) =
      A.localImageDefectENNReal ℓ (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.subInProof_84 ℓ h κ (S.map (intMatrixCast 𝔽 t))) ((E.subInProof_84 ℓ h ι S).map t)
  rw [Fintype.card_fin, grpOverIdentity_10, h.map, grpOverIdentity_10, E.st.evalDistinctIdentity_9] at key
  exact key

end NumberFieldBasisFinrankActData
end Arithmetic.AllDegreesForm

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

namespace ClosedSubMatrixActData
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : ClosedSubmoduleSystem} (h : ClosedSubMatrixActData T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def subInProof_88 (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ :=
  (h.e κ).symm ((h.e ι X).map (funcGtCardIdentity ω t))

theorem matrixFinrankEq (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.subInProof_88 ω (intMatrixCast (𝓞 𝔽) t) X =
    X.map t := by
  have hc : intMatrixCast ℤ (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t) = matrixInProof_109 (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [subInProof_88, matrixOfApplyEq_2, hc, ← h.map, OrderIso.symm_apply_apply]

theorem mulIdentity_248 (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.subInProof_88 ω (t * s) X = h.subInProof_88 ω t (h.subInProof_88 ω s X) := by
  rw [subInProof_88, subInProof_88, subInProof_88, OrderIso.apply_symm_apply, SubmoduleSystem.Sub.hIdentity, mulIdentity_348]

theorem mapSupSubmoduleSystemEq (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.subInProof_88 ω t (X ⊔ X') = h.subInProof_88 ω t X ⊔ h.subInProof_88 ω t X' := by
  rw [subInProof_88, subInProof_88, subInProof_88, (h.e ι).map_sup, SubmoduleSystem.Sub.subDirectSumSubmodules, (h.e κ).symm.map_sup]

theorem addBound_109 (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.subInProof_88 ω (t + t') X ≤ h.subInProof_88 ω t X ⊔ h.subInProof_88 ω t' X := by
  rw [subInProof_88, subInProof_88, subInProof_88, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, addIdentity_293]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [arithmeticActionIdentity_5]
  exact add_mem (SubmoduleSystem.Sub.iffIffConst.1 le_sup_left (SubmoduleSystem.Sub.specIffTop.2 ⟨x, hx, rfl⟩))
    (SubmoduleSystem.Sub.iffIffConst.1 le_sup_right (SubmoduleSystem.Sub.specIffTop.2 ⟨x, hx, rfl⟩))

end ClosedSubMatrixActData

namespace NumberFieldBasisFinrankActData
variable {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω) (ℓ : Nat.Primes) {T' : ClosedSubmoduleSystem}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem grpOverLeIffLeLe (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.subInProof_88 ω t (E.subInProof_84 ℓ h ι S) ≤ E.subInProof_84 ℓ h κ (S.map (mvPolynomialFractionRing t)) := by
  change (h.e κ).symm ((h.e ι (E.subInProof_84 ℓ h ι S)).map (funcGtCardIdentity ω t)) ≤
    (h.e κ).symm (A.realize ℓ (E.st.e κ (S.map (mvPolynomialFractionRing t))))
  rw [grpOverIdentity_10, (h.e κ).symm.le_iff_le, E.st.map, matrixOfApplyEq E.b_eq]
  exact A.map_realize_le ℓ _ _

end NumberFieldBasisFinrankActData
end Arithmetic.AllDegreesForm

end

end

section

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

namespace NumberFieldBasisFinrankActData
variable {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω) (ℓ : Nat.Primes) {T' : ClosedSubmoduleSystem}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))

private theorem matrixIdentity_519 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (intMatrixCast ℚ (funcGtCardIdentity ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : mvPolynomialFractionRing (Matrix.of fun _ _ : Unit => c) =
      (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [mvPolynomialFractionRing]
  rw [← matrixOfApplyEq E.b_eq, ← E.st.map, ht, matrixEqS_2 hc']

private theorem grpOverBound_15 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.realize ℓ (E.st.e Unit S)).map (funcGtCardIdentity ω (Matrix.of fun _ _ : Unit => c)) ≤
        A.realize ℓ (E.st.e Unit S) := by
  have key := A.map_realize_le ℓ (funcGtCardIdentity ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [matrixIdentity_519 E c hc S] at key

private theorem grpOverIdentity_23 (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.realize ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
        (funcGtCardIdentity ω (Matrix.of fun _ _ : Unit => a)) =
      (A.realize ℓ (E.st.e Unit S)).map (funcGtCardIdentity ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set CoeffConstantZeroCondition := A.realize ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := funcGtCardIdentity ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.isPure_and_localRank_eq_rank ℓ (E.st.e Unit S)).1
  have hC : CoeffConstantZeroCondition ∈ T.C _ := hpure.1
  have hordBound_2 : O ∈ T.C _ := ClosedSubmoduleSystem.hSSIdentityMem
  refine le_antisymm ?_ (le_inf (grpOverBound_15 E ℓ a ha S) (SubmoduleSystem.Sub.monoIdentity _ hpure.2.1))
  set Y := CoeffConstantZeroCondition ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.map_mem_C R O hordBound_2)
  set Z := O ⊓ Y.comap R
  have hZImpl : Z ∈ T.C _ := T.inf_comap_mem_C R O hordBound_2 Y hY
  have algebraMapInProof_154 : Z.map R = Y := by
    rw [SubmoduleSystem.Sub.comapSubmoduleIdentity_2]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have hSubtypeDistinct : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := funcGtCardIdentity ω (Matrix.of fun _ _ : Unit => a')
  have hCardLeR : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) =
        intMatrixCast (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, intMatrixCast,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq,
            smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show funcGtCardIdentity ω _ * funcGtCardIdentity ω _ = _
    rw [← mulIdentity_348, e1, matrixOfApplyEq_2, matrixIdentity_357]
    exact Matrix.ext fun i j => by simp only [intMatrixCast, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.scale (padicValInt ℓ q) Z := A.subgroupEquivProd ℓ Z hZImpl q hq
  have h2 : CoeffConstantZeroCondition ⊓ O.map (q • 1) = T.scale (padicValInt ℓ q) CoeffConstantZeroCondition := by
    rw [A.subgroupEquivProd ℓ O hordBound_2 q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ CoeffConstantZeroCondition ⊓ O.map (q • 1) := by
    rw [← hCardLeR, ← SubmoduleSystem.Sub.hIdentity, ← SubmoduleSystem.Sub.hIdentity, algebraMapInProof_154]
    exact le_inf ((SubmoduleSystem.Sub.monoIdentity _ inf_le_left).trans (grpOverBound_15 E ℓ a' hSubtypeDistinct S))
      (SubmoduleSystem.Sub.monoIdentity _ inf_le_right)
  rw [h1, h2] at h3
  rw [← algebraMapInProof_154]
  exact SubmoduleSystem.Sub.monoIdentity _ ((ClosedSubmoduleSystem.monotoneInProof _ hZImpl hC).1 h3)

theorem relEqENNReal_15 (hs : E.PrimesSubCondition_9 fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit)
    (ha : a ≠ 0) :
    T'.rel (E.subInProof_84 ℓ h Unit S) (h.subInProof_88 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * FiniteMassSubmoduleSystem.rank S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [ArithmeticGaussianGeometry.localImageDefectENNReal] at hidx
  rw [matrixIdentity_519 E a ha S] at hidx
  have hrel := h.rel (E.subInProof_84 ℓ h Unit S) (h.subInProof_88 ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have hopImpl : h.e Unit (h.subInProof_88 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
          (funcGtCardIdentity ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [ClosedSubMatrixActData.subInProof_88, OrderIso.apply_symm_apply, h.submoduleSystemSubEq_3]
  rw [E.grpOverIdentity_10, hopImpl, ← (A.pl ℓ).T.rel_inf,
    grpOverIdentity_23 E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * FiniteMassSubmoduleSystem.rank S =
      padicValInt ℓ (Algebra.norm ℤ a) * FiniteMassSubmoduleSystem.rank S / finrank ℚ 𝔽 by
        ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne')
        (ENNReal.natCast_ne_top _)]
  exact hrel

end NumberFieldBasisFinrankActData
end Arithmetic.AllDegreesForm

end

end
