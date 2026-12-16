module
public import P.ThetaNullHeights.SymmetricForms.Forms
public import P.ThetaNullHeights.PDerivationLifts.EvalRed

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open PDerivationLifts Matrix

namespace ArithmeticAbelianHeightsCondition_152

variable {k : Type} [Field k] {𝒮 : UltrafilterTendstoTendstoCharZero k} {T A : Type} [CommRing T] [Algebra k T] [Field A]
  (M : ModelInProof 𝒮 T) (y : T →+* A)

def adjugateEqPerm (l : RankFuncCarrier 𝒮) (w : 𝒮.SubfieldWittVectorCondition → A) : A :=
  (updateCol (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
    (j.elim 0 fun b => M.funcDualNumber.finrankEqLogHeight y (M.subgroupGtArithmeticAction.formsInProof (M.funcDualNumber.func (l.1 b)))) (l.2 i))
    none fun i => w (l.2 i)).det

def toFunMapAdd_35 (l : RankFuncCarrier 𝒮) : (𝒮.SubfieldWittVectorCondition → A) →ₗ[A] A where
  toFun := adjugateEqPerm M y l
  map_add' w w' := by
    simp only [adjugateEqPerm]
    rw [show (fun i => (w + w') (l.2 i)) = (fun i => w (l.2 i)) + fun i => w' (l.2 i) from rfl,
      det_updateCol_add]
  map_smul' c w := by
    simp only [adjugateEqPerm, RingHom.id_apply, smul_eq_mul]
    rw [show (fun i => (c • w) (l.2 i)) = c • fun i => w (l.2 i) from rfl, det_updateCol_smul]

@[simp] theorem locEq (l : RankFuncCarrier 𝒮) (w : 𝒮.SubfieldWittVectorCondition → A) : toFunMapAdd_35 M y l w = adjugateEqPerm M y l w := rfl

theorem ringHomMapDetEq_4 (l : RankFuncCarrier 𝒮) (ω : M.subgroupGtArithmeticAction.formsImpl) : y (evalEqUniv M l ω) = adjugateEqPerm M y l (M.funcDualNumber.finrankEqLogHeight y ω) := by
  rw [updateColIdentity, RingHom.map_det, adjugateEqPerm]
  congr 1
  ext i j
  cases j <;> simp [updateCol_apply, BaseRedAlgebraMapOnFunData.FuncFormFormsOnFunData.finrankEqLogHeight]

theorem locEqEq (l : RankFuncCarrier 𝒮) (ω : M.subgroupGtArithmeticAction.formsImpl) :
    y (evalEqUniv M l ω) = toFunMapAdd_35 M y l (M.funcDualNumber.finrankEqLogHeight y ω) := by
  rw [locEq, ringHomMapDetEq_4]

end ArithmeticAbelianHeightsCondition_152

open ArithmeticAbelianHeightsCondition_152 in
public theorem nontrivialLoc_2 : ArithmeticAbelianHeightsCondition_152 := by
  intro p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hP A _ x f I ξ ⟨a, y, hy, ⟨e, he⟩, β, hβ⟩ hNeInProof
  obtain ⟨δ, frameDim, ϖ, -, hϖ, hPl⟩ := hP.2 a
  have : Nontrivial (𝒜.Loc a) := y.domain_nontrivial
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom
    (f := (algebraMap (𝒜.Loc a) (𝒜.loc a).Total).comp (algebraMap k (𝒜.Loc a)))
    ((𝒜.loc a).subgroupGtArithmeticAction.injective.comp (algebraMap k (𝒜.Loc a)).injective) p
  have : CharP A p := charP_of_injective_ringHom (f := y.comp (algebraMap k (𝒜.Loc a)))
    (y.comp (algebraMap k (𝒜.Loc a))).injective p
  simp only [map_mul] at hNeInProof
  obtain ⟨hW, hD⟩ := mul_ne_zero_iff.mp hNeInProof
  obtain ⟨Ψ, hexact, idealSpan_48⟩ := Arithmetic.AbelianHeights.PDerivationLifts.chartOrigin_2 p _ _ _ _ _ _ _ _ (𝒜.loc a).subgroupGtArithmeticAction
  obtain ⟨ω, hω⟩ := 𝒜.split a
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin 𝒮.dim → (𝒮.SubfieldWittVectorCondition → A) →ₗ[A] A, ∀ b v, Φ b v = ∑ L, v L * e (Ψ b (ω L)) :=
    ⟨fun b =>
      { toFun := fun v => ∑ L, v L * e (Ψ b (ω L))
        map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }, fun _ _ => rfl⟩
  have hvalImpl : ∀ b ϑ, Φ b ((𝒜.loc a).funcDualNumber.finrankEqLogHeight y ϑ) = e (Ψ b ϑ) := by
    intro b ϑ
    conv_rhs => rw [hω ϑ, map_sum, map_sum]
    simp [hΦ, BaseRedAlgebraMapOnFunData.FuncFormFormsOnFunData.finrankEqLogHeight, Algebra.smul_def, he]
  obtain ⟨w, starInProof_8⟩ : ∃ w : Fin 𝒮.dim → 𝒮.SubfieldWittVectorCondition → A, ∀ a', w a' = (𝒜.loc a).funcDualNumber.finrankEqLogHeight y (frameDim f a') +
      ∑ i, ξ i • (𝒜.loc a).funcDualNumber.finrankEqLogHeight y (ϖ f i a') := ⟨_, fun _ => rfl⟩
  have hε : y ((𝒜.loc a).subgroupGtArithmeticAction.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) ≠ 0 := by
    rw [(𝒜.loc a).hBaseEqCoord, map_pow, hy]
    exact pow_ne_zero p hW
  have hw : ∀ a' b, Φ b (w a') =
      if a' = b then y ((𝒜.loc a).subgroupGtArithmeticAction.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) else 0 := by
    intro a' b
    simp [starInProof_8, map_sum, hvalImpl, idealSpan_48 _ _ _ (hϖ f).1, idealSpan_48 _ _ _ ((hϖ f).2 _), he, apply_ite y]
  obtain ⟨c, hc⟩ : ∃ c : Fin 𝒮.dim → Fin 𝒮.dim → A, ∀ j b,
      c j b = y ((𝒜.loc a).subgroupGtArithmeticAction.base ((η.loc a).η (I j) b)) ^ p := ⟨_, fun _ _ => rfl⟩
  have periodPair : ∀ j l, x (P₀ l f (I j)) + ∑ i, x (P l f (I j) i) * ξ i =
      toFunMapAdd_35 (𝒜.loc a) y l (∑ a', c j a' • w a') := by
    intro j l
    obtain ⟨h0, h1⟩ := hPl l f (I j)
    simp only [← hy, h0, h1, baseInProof_6, map_sum, map_mul, map_pow, locEqEq, hc, starInProof_8, map_add,
      map_smul, smul_eq_mul]
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [Fintype.linearIndependent_iff]
  intro lam hlam
  obtain ⟨arithmeticRoth, hAlgebraMapCoeff⟩ : ∃ arithmeticRoth : 𝒮.SubfieldWittVectorCondition → A, arithmeticRoth = ∑ j, lam j • ∑ a', c j a' • w a' := ⟨_, rfl⟩
  have hzeroImpl : ∀ l, adjugateEqPerm (𝒜.loc a) y l arithmeticRoth = 0 := by
    intro l
    have h := congrFun hlam l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, periodPair, Pi.zero_apply] at h
    rw [← locEq, hAlgebraMapCoeff, map_sum]
    simpa only [map_smul, smul_eq_mul] using h
  have hspanImpl : arithmeticRoth ∈ Submodule.span A
      (Set.range fun b => (𝒜.loc a).funcDualNumber.finrankEqLogHeight y ((𝒜.loc a).subgroupGtArithmeticAction.formsInProof ((𝒜.loc a).funcDualNumber.func (β b)))) := by
    by_contra hn
    have hli : LinearIndependent A fun o : Option (Fin 𝒮.rank) => o.elim arithmeticRoth fun b =>
        (𝒜.loc a).funcDualNumber.finrankEqLogHeight y ((𝒜.loc a).subgroupGtArithmeticAction.formsInProof ((𝒜.loc a).funcDualNumber.func (β b))) :=
      linearIndependent_option.mpr ⟨hβ, hn⟩
    obtain ⟨γ, hγ⟩ := Arithmetic.AbelianHeights.PDerivationLifts.matrixLinearIndependent A _ _ _ hli
    apply hγ
    have h := hzeroImpl (β, γ)
    rw [adjugateEqPerm] at h
    convert h using 2
    ext i j
    cases j <;> simp [updateCol_apply]
  have hkerImpl : ∀ b, Φ b arithmeticRoth = 0 := fun b => LinearMap.mem_ker.mp <| (Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [hvalImpl, hexact, map_zero]))) hspanImpl
  have hmuImpl : ∀ b, ∑ j, lam j * c j b = 0 := by
    intro b
    have h := hkerImpl b
    simp only [hAlgebraMapCoeff, map_sum, map_smul, hw, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    have h' : (∑ j, lam j * c j b) * y ((𝒜.loc a).subgroupGtArithmeticAction.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) = 0 := by
      rw [Finset.sum_mul]
      simpa only [mul_assoc] using h
    exact (mul_eq_zero.mp h').resolve_right hε
  have hdetImpl : (Matrix.of fun j b => c j b).det ≠ 0 := by
    have hC : (Matrix.of fun j b => c j b) = (frobenius A p).mapMatrix
        ((y.comp (𝒜.loc a).subgroupGtArithmeticAction.base).mapMatrix (Matrix.of fun i => (η.loc a).η (I i))) := by
      ext j b
      simp [hc, frobenius_def]
    rw [hC, ← RingHom.map_det, ← RingHom.map_det, (η.loc a).det_eq I, RingHom.comp_apply,
      (𝒜.loc a).hBaseEqCoord, hy, frobenius_def]
    exact pow_ne_zero p hD
  have hvImpl : lam ᵥ* (Matrix.of fun j b => c j b) = 0 := by
    ext b
    simpa [vecMul, dotProduct] using hmuImpl b
  intro j
  simpa using congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdetImpl hvImpl) j
