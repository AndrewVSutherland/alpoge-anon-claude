import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.NumberFieldDescent.RelativeInequalityAt
import P.TranscendenceValuations.DualDerivationBases.MvPolynomialEqAdjoin
set_option autoImplicit false

namespace SmallPointsDescent.M.MapsIsHomogeneousXPowTheory
end SmallPointsDescent.M.MapsIsHomogeneousXPowTheory
namespace SmallPointsDescentNumberField.M.MapsIsHomogeneousXPowTheory
open SmallPointsDescent SmallPointsDescent.M.MapsIsHomogeneousXPowTheory
variable [matrixInProof_40]
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights UniformBoundedness EffectiveElimination
open EffectiveElimination.C (vEqZero)
variable {M κ : ℕ} {K : Type} [Field K] (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K)
theorem isHomogeneousInProof_21 {P : subringInProof_4 (κ + 1) K} {m : ℕ} (h : P.IsHomogeneous m) : (inlGtInr e n P).IsHomogeneous m :=
  one_mul m ▸ h.aeval _ fun i => by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
    exacts [isHomogeneous_X _ _, .sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i, isHomogeneous_X _ _]
theorem evalIdentity_106 (x : Fin (M + 1) → K) (P : subringInProof_4 (κ + 1) K) :
    eval x (inlGtInr e n P) = eval (Fin.cons (x (e 0)) (Fin.cons (∑ i, n i * x i) fun j => x (e j.succ))) P :=
  (aeval_bind₁ x _ P).trans (congrArg (aeval · P) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun _ => by simp))))
theorem evalIdentity_41 (w : Fin (κ + 1) → K) (P : subringInProof_4 (κ + 1) K) : eval w (detIsHomogeneous P) = eval (Fin.cons 1 w) P :=
  (aeval_bind₁ w _ P).trans (congrArg (aeval · P) (_root_.funext (Fin.cases (by simp) fun _ => by simp)))
theorem iNotMem_2 {I : Ideal (subringInProof_4 M K)} (h : ∀ P : subringInProof_4 κ K, rename e P ∈ I → P = 0) : X (e 0) ∉ I := fun m =>
  X_ne_zero 0 (h (X 0) (by rwa [rename_X]))
theorem hyqImpl (fr : MatrixIsHomogeneousCondition) : FilterIsHomogeneousCondition := fun M κ δ D σ b ⟨one, p, a, a0, sp⟩ => by
  obtain ⟨L, _, _, x, hx⟩ := mvPolynomialMatrix.gen D.prime
  have hf := fun N d u => ((fr AlgebraicClosureCarrier N d).1 u).1
  have h0 := iNotMem_2 _ p.ind
  have hA := fun i => isHomogeneousInProof_21 σ.e (b ∘ σ.n) (hf _ _ (b ∘ σ.a i))
  have hE := fun i => ((hA i).mul (isHomogeneous_X _ (σ.e 0))).sub ((hA (σ.e 0)).mul (isHomogeneous_X _ i))
  have hH := (p.key _ _ (hf _ _ _)).2 dvd_rfl
  have x1 : x (σ.e 0) ≠ 0 := fun z => h0 ((hx _).1 ((aeval_X _ _).trans z))
  have mem : ∀ {P m}, P.IsHomogeneous m → (σ.SubalgebraCondition b P ↔ P ∈ D.I) := fun {P m} h => by
    rw [submoduleInProof_7.SubalgebraCondition, show bind₁ (fun i => detIsHomogeneous (σ.A b i)) P = detIsHomogeneous (aeval (σ.A b) P) from (comp_aeval_apply _ detIsHomogeneous P).symm,
      ← p.key _ _ (h.aeval _ fun _ => hf _ _ _), ← hx, ← hx, comp_aeval_apply, comp_aeval_apply,
      show (fun i => aeval x (inlGtInr σ.e (b ∘ σ.n) (σ.A b i))) = (aeval x (σ.π b (σ.A b (σ.e 0))) / x (σ.e 0)) • x from _root_.funext fun i => by
        have := (hx _).2 (p.eq i)
        rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← this, mul_div_cancel_right₀ _ x1],
      mvPolynomialMatrix.hsmulImpl h, mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero (mt (hx _).1 p.off) x1))]
  have mF : ∀ {P m}, P.IsHomogeneous m → (σ.SubalgebraCondition b (bind₁ (σ.F b) P) ↔ P ∈ D.I) := fun {P m} h => by
    refine (mem (h.aeval _ fun _ => hf _ _ _)).trans (Iff.trans ?_ ⟨mvPolynomialMatrix.mvPolynomialEqAdjoin D.prime D.hom D.isHomogeneousInProof (two_pos.trans_le D.two).ne' D.maps D.nd,
      D.maps P⟩)
    rw [← hx, ← hx, comp_aeval_apply, aeval_bind₁, show (fun i => aeval x (σ.F b i)) = algebraMap AlgebraicClosureCarrier L a • fun i => aeval x (D.F i) from
      _root_.funext fun i => by simpa [sub_eq_zero] using (hx _).2 (sp i).1, mvPolynomialMatrix.hsmulImpl h,
      mul_eq_zero_iff_left (pow_ne_zero _ ((map_ne_zero _).2 a0))]
  refine ⟨⟨one, p.vanishingIdealEqIdeal, mt (mem (isHomogeneous_X _ _)).1 h0, fun j => ?_, (mF (isHomogeneousInProof_21 _ _ (hf _ _ _))).2 hH, fun i => (mF (hE i)).2 (p.eq i),
    fun m => (D.prime.mem_or_mem ((mF ((isHomogeneous_X _ _).mul (hA _))).1 m)).elim h0 p.off, fun i => (mem ((isHomogeneous_X_pow _ _).sub
      (.sum _ _ _ fun l _ => (hf _ _ _).mul (hf _ _ _)))).2 (sp i).2⟩, hA _, fun z m z1Impl z0 => ?_⟩
  · simpa [detIsHomogeneous] using (p.key (σ.A b (σ.e j.succ) * X 0 - σ.A b (σ.e 0) * X j.succ.succ) _ (((hf _ _ _).mul (isHomogeneous_X _ _)).sub
      ((hf _ _ _).mul (isHomogeneous_X _ _)))).1 (by simpa [inlGtInr] using p.eq (σ.e j.succ))
  have v : ∀ R, eval (Fin.cons (∑ i, (b ∘ σ.n) i * z i) fun j => z (σ.e j.succ)) (detIsHomogeneous R) = eval z (σ.π b R) := fun R => by
    rw [evalIdentity_41, evalIdentity_106, z1Impl]
  refine ⟨_, (v _).trans (mvPolynomialMatrix.subringInProof_3.ev m hH), (v _).trans_ne z0, fun i => ?_⟩
  have := mvPolynomialMatrix.subringInProof_3.ev m (p.eq i)
  rwa [map_sub, map_mul, map_mul, eval_X, eval_X, z1Impl, mul_one, sub_eq_zero, ← v, ← v] at this
end SmallPointsDescentNumberField.M.MapsIsHomogeneousXPowTheory
